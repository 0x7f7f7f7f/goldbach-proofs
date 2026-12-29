import Conjectures.TriangleLogSaving.Hd04.HBDef
import Conjectures.TriangleLogSaving.Hd04.FourSieve

open Finset Real
noncomputable section
namespace HD04.HB

def rate (n : ℕ) : ℝ := FourSieve.W n / (n:ℝ)

theorem rate_nonneg (n : ℕ) : 0 ≤ rate n :=
  div_nonneg (zero_le_one.trans (FourSieve.one_le_W n)) (Nat.cast_nonneg n)

private theorem rate_mul {a b : ℕ} {A B : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hA : rate a ≤ A) (hB : rate b ≤ B) : rate (a*b) ≤ A*B := by
  refine le_trans ?_ (mul_le_mul hA hB (rate_nonneg b) ((rate_nonneg a).trans hA))
  rw [rate, rate, rate, Nat.cast_mul, div_mul_div_comm]
  exact div_le_div_of_nonneg_right (FourSieve.W_mul ha hb) (by positivity)

private theorem rate_prime {d t : ℕ} (hd : 0 < d) (ht : t.Prime) (hdt : d < 2*t) :
    rate t ≤ 64 / (d:ℝ) := by
  have htp := ht.pos
  rw [rate, div_le_div_iff₀ (by positivity) (by positivity)]
  have hle : (d:ℝ) < 2*t := by exact_mod_cast hdt
  exact (mul_le_mul_of_nonneg_right (FourSieve.W_prime ht) (Nat.cast_nonneg d)).trans (by linarith)

def weight (h : Profile) : ℝ :=
  FourSieve.W h.1 * (rate h.2.1 * (rate h.2.2.1 * (rate h.2.2.2.1 * rate h.2.2.2.2)))

theorem weight_nonneg (h : Profile) : 0 ≤ weight h :=
  mul_nonneg (zero_le_one.trans (FourSieve.one_le_W _)) (mul_nonneg (rate_nonneg _)
    (mul_nonneg (rate_nonneg _) (mul_nonneg (rate_nonneg _) (rate_nonneg _))))

def factor (K : ℝ) (Y d : ℕ) : ℝ :=
  K * (64 / (d:ℝ))^2 * (Y:ℝ)^2000 / (log Y)^4

theorem factor_nonneg {K : ℝ} (hK : 1 ≤ K) (Y d : ℕ) : 0 ≤ factor K Y d := by
  have hk := zero_le_one.trans hK
  unfold factor
  positivity

def cost (K : ℝ) (Y d : ℕ) (h : Profile) : ℝ :=
  factor K Y d * weight h + K * (Y:ℝ)^16

theorem cost_nonneg {K : ℝ} (hK : 1 ≤ K) (Y d : ℕ) (h : Profile) : 0 ≤ cost K Y d h := by
  exact add_nonneg (mul_nonneg (factor_nonneg hK Y d) (weight_nonneg h))
    (mul_nonneg (zero_le_one.trans hK) (by positivity))

private theorem switch (k w v x n l : ℝ) :
    k*w*v*x / (n*l^4) = k*w*x/l^4 * (v/n) := by
  simp only [div_eq_mul_inv, mul_inv]
  ring

private theorem reorder (k w x l r a b c e : ℝ) :
    k*w*x/l^4 * (r*a*(r*b)*c*e) = k*r^2*x/l^4 * (w*(a*(b*(c*e)))) := by ring

theorem cost_bound {K : ℝ} (hK : 1 ≤ K) {Y d : ℕ} (hd : 0 < d) (m a b c e t s : ℕ)
    (hh : (m,a,b,c,e) ∈ box Y) (ht : t.Prime) (hs : s.Prime)
    (hdt : d < 2*t) (hds : d < 2*s) :
    K * FourSieve.W m * FourSieve.W (t*a*(s*b)*c*e) * (Y:ℝ)^2000 /
        (((t*a*(s*b)*c*e:ℕ):ℝ) * (log Y)^4) + K * (Y:ℝ)^16 ≤ cost K Y d (m,a,b,c,e) := by
  simp only [box, mem_product, mem_Icc] at hh
  obtain ⟨_, ⟨ha,_⟩, ⟨hb,_⟩, ⟨hc,_⟩, ⟨he,_⟩⟩ := hh
  have hta := rate_mul ht.pos ha (rate_prime hd ht hdt) le_rfl
  have hsb := rate_mul hs.pos hb (rate_prime hd hs hds) le_rfl
  have hp := Nat.mul_pos (Nat.mul_pos ht.pos ha) (Nat.mul_pos hs.pos hb)
  have hpair := rate_mul (Nat.mul_pos ht.pos ha) (Nat.mul_pos hs.pos hb) hta hsb
  have hprod := rate_mul (Nat.mul_pos hp hc) he (rate_mul hp hc hpair le_rfl) le_rfl
  have hk := zero_le_one.trans hK
  have hw := zero_le_one.trans (FourSieve.one_le_W m)
  unfold cost
  refine add_le_add ?_ le_rfl
  rw [switch]
  refine (mul_le_mul_of_nonneg_left hprod
    (by positivity : 0 ≤ K * FourSieve.W m * (Y:ℝ)^2000 / (log Y)^4)).trans_eq ?_
  exact reorder K (FourSieve.W m) ((Y:ℝ)^2000) (log Y) (64 / (d:ℝ))
    (rate a) (rate b) (rate c) (rate e)

end HD04.HB
