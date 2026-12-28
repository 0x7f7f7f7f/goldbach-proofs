import Conjectures.TriangleLogSaving.Rv01.DiskModes

noncomputable section
namespace TriangleRv01.Circle
open Complex Osc Low Finset
open PrimeRows (X)
open scoped ComplexConjugate Classical
variable {c : Case}

lemma component_term (z u : ℂ) (n : ℕ) (f : ℕ → ℝ) :
    ((component c z u).amp n (f n) + (component c z u).opp.amp n (f n)).re =
      (u * term c.G f z n).re := by
  let W := Rsv.th c.G z + (f n:ℂ) - z * (Real.log n:ℂ)
  have he : (component c z u).opp.amp n (f n) =
      conj (u * exp (-W * I) / (Real.sqrt n:ℂ)) := by
    simp only [component,Component.opp,Component.amp,map_div₀,map_mul,← exp_conj,
      map_neg,conj_I,neg_mul_neg,W,map_sub,map_add,conj_ofReal]
  rw [he,add_re,conj_re,← add_re]
  change (u * exp (W * I) / (Real.sqrt n:ℂ) + _).re =
    (u * (2 * Complex.cos W / (Real.sqrt n:ℂ))).re
  congr 1
  rw [Complex.cos]
  ring

lemma Component.rotate (b : Component) (n : ℕ) (v : ℝ) :
    b.amp n (v+Real.pi) = - b.amp n v := by
  rw [amp,amp,ofReal_add,show (b.th + ((v:ℂ)+(Real.pi:ℂ)) - b.z*(Real.log n:ℂ))*I =
    (b.th + (v:ℂ) - b.z*(Real.log n:ℂ))*I + Real.pi*I by ring,exp_add,exp_pi_mul_I]
  ring

lemma Component.factor (b : Component) {p r k l : ℕ} (hp : 0 < p)
    {δ y m v t : ℝ} (hn : Real.log (r*p^k*l:ℕ) = Real.log l + y) :
    (Real.sqrt p:ℂ)^k * b.amp (r*p^k*l) (δ+(v+2*Real.pi*t)) =
      b.amp l δ * exp (b.rate m * (y:ℂ)) * cis (v-m*y) / (Real.sqrt r:ℂ) * turn t := by
  have he : exp ((b.th + ((δ+(v+2*Real.pi*t):ℝ):ℂ) - b.z*(Real.log (r*p^k*l:ℕ):ℂ))*I) =
      exp ((b.th + (δ:ℂ) - b.z*(Real.log l:ℂ))*I) *
        exp (b.rate m*(y:ℂ)) * cis (v-m*y) * turn t := by
    rw [cis,turn,← exp_add,← exp_add,← exp_add,rate,hn]
    congr 1
    push_cast
    ring
  have hs : (Real.sqrt (r*p^k*l:ℕ):ℂ) =
      (Real.sqrt r:ℂ) * (Real.sqrt p:ℂ)^k * (Real.sqrt l:ℂ) := by
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by positivity),Many.root_nat (Nat.cast_nonneg _)]
    push_cast
    rfl
  have ht : (Real.sqrt p:ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hp)).ne'
  rw [amp,amp,he,hs]
  field_simp

namespace Scene
variable (s : Scene c)

def constant := (s.u*remTerm c.K s.z + s.v*remTerm c.K s.w).re

def signal (n : ℕ) (φ : ℝ) := (∑ i : Fin 4, (s.branch i).amp n φ).re

lemma signal_term (n : ℕ) (f : ℕ → ℝ) :
    s.signal n (f n) = (s.u * term c.G f s.z n + s.v * term c.G f s.w n).re := by
  rw [signal,Fin.sum_univ_four,add_assoc _ _ ((s.branch 3).amp n _),add_re]
  exact (congrArg₂ (· + ·) (component_term (c:=c) s.z s.u n f)
    (component_term (c:=c) s.w s.v n f)).trans (add_re _ _).symm

lemma signal_rotate (n : ℕ) (φ : ℝ) :
    s.signal n (φ+Real.pi) = -s.signal n φ := by
  simp only [signal,Component.rotate,sum_neg_distrib,neg_re]

def tone (q : ℕ) (n : ℕ) (x : X c.K) : ℝ :=
  Real.sqrt c.p ^ n.factorization c.p * s.signal n (c.phase q s.a.e.twist x n)

lemma tone_ct (q n : ℕ) : Continuous (s.tone q n) := by
  have hh : Continuous (fun x => c.phase q s.a.e.twist x n) := by
    simp only [Case.phase,Pi.add_apply,PrimeRows.angle,PrimeRows.coord]
    split_ifs <;> fun_prop
  unfold tone signal Component.amp
  fun_prop

def poly (q : ℕ) (z : ℂ) (x : X c.K) : ℂ :=
  (s.constant:ℂ) + ∑ n ∈ Icc 1 c.K,
    if c.keep n then z ^ n.factorization c.p * (s.tone q n x:ℂ) else 0

lemma real_poly (q : ℕ) (t : ℝ) (x : X c.K) :
    s.poly q t x = (Case.project s.z s.w s.u s.v (c.wave q s.a.e.twist t x):ℂ) := by
  rw [Case.project,Case.wave,Case.wave,mul_add,mul_add,add_add_add_comm,
    Complex.add_re,mul_sum,mul_sum,← sum_add_distrib,re_sum,ofReal_add,ofReal_sum,poly]
  congr 1
  refine sum_congr rfl ?_
  intro n hn
  by_cases h : c.keep n
  · rw [if_pos h,Case.scaleAt,if_pos h,
      mul_left_comm s.u,mul_left_comm s.v,← mul_add,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,tone,s.signal_term,
      mul_pow]
    simp only [ofReal_mul,ofReal_pow]
    ring
  simp [h,Case.scaleAt]

end Scene
end TriangleRv01.Circle
end
