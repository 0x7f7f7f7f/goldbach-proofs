import Conjectures.TriangleLogSaving.Rv01.DiskSignal

noncomputable section
namespace TriangleRv01.Circle.Scene
open Complex Osc Low Finset
open PrimeRows (X)
open scoped Classical
variable {c : Case} (s : Scene c) {r k l q : ℕ}

def carrier (q : ℕ) (x : Point c) (r k : ℕ) :=
  cis (s.a.wheel q x k - s.a.e.center * Plan.strip c r k)

def array (q : ℕ) (x : Point c) (r k : ℕ) :=
  (s.modes x).value (Plan.strip c r k) * s.carrier q x r k / (Real.sqrt r:ℂ)

lemma array_norm (q : ℕ) (x : Point c) (r k : ℕ) :
    ‖s.array q x r k‖ = ‖(s.modes x).value (Plan.strip c r k)‖ / Real.sqrt r := by
  rw [array,norm_div,norm_mul,carrier,cis_norm,mul_one,norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]

lemma sum_norm (q : ℕ) (x : Point c) (k : ℕ) (b : ℝ) :
    ∑ r ∈ c.band b c.H, ‖s.array q x r k‖^2 = (s.modes x).energy b (shift c k) := by
  refine sum_congr rfl ?_
  intro r hr
  rw [s.array_norm,div_pow,Real.sq_sqrt (Nat.cast_nonneg _),Plan.strip]

lemma estimates (q : ℕ) (x : Point c) (hm : (s.modes x).Controlled) :
    s.a.Estimates (s.array q x) := by
  have hz : shift c 0 = 0 := by simp [shift]
  refine ⟨?_,?_,?_⟩
  · intro r hr
    obtain ⟨hp,_,_,hy,hu⟩ := band_mem.mp hr
    have hb := (hm 0 ⟨le_rfl,zero_le_one.trans s.a.D.zlo⟩).2 (Real.log r) ⟨hy,hu⟩
    have eq : Real.exp (-Real.log r/2) = (Real.sqrt r)⁻¹ := by
      rw [neg_div,Real.exp_neg,Real.sqrt_eq_rpow,Real.rpow_def_of_pos (Nat.cast_pos.mpr hp)]
      ring_nf
    rw [eq,inv_mul_eq_div] at hb
    rw [s.array_norm,Plan.strip,hz]
    exact hb
  · intro k hk
    change ∑ r ∈ c.band 0 c.H, ‖s.array q x r k‖^2 ≤
      c.b.x * (1 + ∑ r ∈ c.band c.Y c.H, ‖s.array q x r 0‖^2)
    rw [s.sum_norm,s.sum_norm,hz]
    exact (hm _ ⟨shift_nn c _,(s.a.e.layer_mem.mp (mem_of_mem_erase hk)).2⟩).1
  intro r hr k hk ht
  have hp := (s.a.row_mem hr).1
  have hu := Nat.mul_pos hp (pow_pos s.a.e.legal.prime.pos k)
  have hg : c.H < Plan.strip c r k := by
    rw [Plan.strip,← s.a.e.log_mul hp]
    exact lt_of_not_ge fun h => (not_le.mpr ht) (log_bound hu h s.a.e.K_pos)
  have hv : (s.modes x).value (Plan.strip c r k) = 0 := by
    refine sum_eq_zero fun l hl => if_neg ?_
    linarith only [hg,Real.log_natCast_nonneg l]
  rw [array,hv,zero_mul,zero_div]

lemma packed_signal (hq : c.adjacent q) (x : Point c) (y : X c.K)
    (hr : r ∈ s.a.rows) (hk : k ∈ s.a.e.layers) (hl : l ∈ s.a.low)
    (h : Real.log l + Plan.strip c r k ≤ c.H) :
    s.tone q (r*c.p^k*l) ((s.a.above q hq).freeze x y) =
    ((∑ i : Fin 4, (s.modes x).coeff l i *
      exp ((s.modes x).rates i * (Plan.strip c r k:ℂ))) *
      s.carrier q x r k / (Real.sqrt r:ℂ) * turn (s.a.angleAt q r k y)).re := by
  obtain ⟨_,_,hv,hn⟩ := s.a.factors hr hk hl
  rw [tone,hv,s.a.angle_full hq x y hr hk hl h,signal,
    ← show ∀ d : ℂ, (((Real.sqrt c.p^k:ℝ):ℂ) * d).re =
        Real.sqrt c.p^k * d.re from by
          intro d
          rw [mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]]
  rw [ofReal_pow,mul_sum,sum_mul,sum_div,sum_mul]
  congr 1
  exact sum_congr rfl fun i _ => (s.branch i).factor (m:=s.a.e.center)
    (v:=s.a.wheel q x k) (δ:=s.a.bottom x l) (t:=s.a.angleAt q r k y) s.a.e.legal.prime.pos hn

lemma transfer (hq : c.adjacent q) (x : Point c) (y : X c.K) (z : ℂ) :
    s.poly q z ((s.a.above q hq).freeze x y) =
      (s.constant:ℂ) + s.a.series q (s.array q x) z y := by
  rw [poly,s.a.regroup,Plan.series]
  congr 1
  refine sum_congr rfl fun r hr => sum_congr rfl fun k hk => ?_
  rw [Plan.piece,sample,array,Modes.value,sum_mul,sum_div,sum_mul,re_sum,ofReal_sum,mul_sum]
  refine sum_congr rfl ?_
  intro l hl
  by_cases h : Real.log l + Plan.strip c r k ≤ c.H
  · rw [if_pos h,if_pos h,(s.a.factors hr hk hl).2.2.1,
      s.packed_signal hq x y hr hk hl h]
  simp only [if_neg h,zero_mul,zero_div,zero_re,ofReal_zero,mul_zero]

end TriangleRv01.Circle.Scene
end
