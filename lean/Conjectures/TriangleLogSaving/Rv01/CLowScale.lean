import Conjectures.TriangleLogSaving.Rv01.CLowProduct

noncomputable section
namespace TriangleRv01.Low
open Osc Real

/-- An auxiliary scale y. The scale x of the comparison theorem is
y^2400000, leaving room for products of logarithmic factors. -/
structure Room (c : Case) where
  b : Osc.Base
  legal : c.Legal
  rich : Osc.Rich b
  link : c.b.x = b.w 2400000
  big : 10^30 ≤ Real.log b.x

theorem room (A : ℝ) : EventuallyFor fun c => ∃ d : Room c, A ≤ Real.log d.b.x := by
  obtain ⟨B,hB⟩ := Osc.fund_bound 1
  let M := max (max (max A (10^30)) B) 2
  refine (EventuallyFor.base (Real.exp (2400000 * M))).imp ?_
  intro c hc hx
  have h : M ≤ Real.log c.b.x / 2400000 := by
    have h' := Real.log_le_log (Real.exp_pos _) hx
    rw [Real.log_exp] at h'
    linarith
  have hr := h.trans (le_trans (le_add_of_nonneg_right zero_le_one)
    (Real.add_one_le_exp _))
  have hy : 2 ≤ Osc.rareBase c.b.x := (le_max_right _ _).trans hr
  let b := Osc.Base.mk (Osc.rareBase c.b.x) hy
  have he : Real.log b.x = Real.log c.b.x / 2400000 := Real.log_exp _
  obtain ⟨hAB,_⟩ := max_le_iff.mp h
  obtain ⟨hAA,hBB⟩ := max_le_iff.mp hAB
  obtain ⟨ha,h₀⟩ := max_le_iff.mp hAA
  have hb : B ≤ b.x := hBB.trans
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  exact ⟨⟨b,hc,(hB b hb).1.toRich,Osc.rare_law c.b.pos hy,h₀.trans_eq he.symm⟩,ha.trans_eq he.symm⟩

def depth (c : Case) := ⌈8*c.Z⌉₊
def outer (c : Case) := ⌈c.H^403⌉₊
def delta (c : Case) := (10000 * Real.log c.H)⁻¹
def stretch (c : Case) := Real.exp (delta c * c.Z)
def radius (c : Case) (p : ℕ) :=
  (if p=c.p then 3/5 else (Real.sqrt p)⁻¹) * Real.exp (delta c * Real.log p)

namespace Room
variable {c : Case} (d : Room c)
include d

lemma scale : c.H = d.b.w 5760000000000 := by
  rw [d.legal.scale, Osc.Base.w, d.link, show (2400000:ℤ) = ↑(2400000:ℕ) from rfl, zpow_natCast,d.b.pow]
  rfl

lemma log_eq : Real.log c.H = 5760000000000 * Real.log d.b.x := by
  rw [d.scale,d.b.w_log]
  norm_num

lemma H_pos : 0 < c.H := lt_of_lt_of_le (by norm_num : (0:ℝ) < 100) d.legal.time.log
lemma H_one : 1 ≤ c.H := le_trans (by norm_num : (1:ℝ) ≤ 100) d.legal.time.log

lemma log_lo : 10^30 ≤ Real.log c.H := by
  rw [d.log_eq]
  linarith [d.big]

lemma log_hi : Real.log c.H ≤ d.b.w 1 := by
  rw [d.scale]
  exact (d.rich.log_cap (by decide)).trans (by linarith [d.b.p 1])

lemma zlo : 1 ≤ c.Z := one_le_pow₀ (by linarith [d.log_lo])
lemma zhi : c.Z ≤ d.b.w 3 := by
  exact (pow_le_pow_left₀ (Real.log_nonneg d.H_one) d.log_hi 3).trans_eq (d.b.pow _ _)
lemma ylo : c.Z ≤ c.Y := pow_le_pow_right₀ (by linarith [d.log_lo] : 1 ≤ Real.log c.H) (by decide)
lemma yhi : c.Y ≤ d.b.w 5 := by
  exact (pow_le_pow_left₀ (Real.log_nonneg d.H_one) d.log_hi 5).trans_eq (d.b.pow _ _)

lemma depth_lo : 8*c.Z ≤ (depth c:ℝ) := Nat.le_ceil _
lemma depth_pos : 0 < depth c := Nat.cast_pos.mp (by linarith [d.depth_lo,d.zlo] : (0:ℝ)<depth c)
lemma depth_hi : (depth c:ℝ) ≤ d.b.w 5 := by
  have he := Nat.ceil_lt_add_one (by linarith [d.zlo] : 0 ≤ 8*c.Z)
  exact he.le.trans (d.b.add_le (d.b.mul_le (d.rich.num (by norm_num)) d.zhi
    (zero_le_one.trans d.zlo) (k:=4) le_rfl) d.b.w0.ge le_rfl (by decide))

lemma outer_lo : c.H^403 ≤ (outer c:ℝ) := Nat.le_ceil _
lemma cast_ceil_pow (n : ℕ) :
    (⌈c.H^n⌉₊:ℝ) ≤ d.b.w (5760000000000*n+1) := by
  have he := Nat.ceil_lt_add_one (pow_nonneg d.H_pos.le n)
  refine he.le.trans (d.b.add_le ?_ d.b.w0.ge (i:=5760000000000*n) le_rfl (by omega))
  rw [d.scale,d.b.pow]

lemma outer_hi : (outer c:ℝ) ≤ d.b.w 2321280000000001 := d.cast_ceil_pow 403

lemma log_prime : Real.log c.p ≤ 400 * Real.log c.H := by
  have he := Real.log_le_log (Nat.cast_pos.mpr d.legal.prime.pos) d.legal.hi
  rw [Real.log_pow] at he
  simpa only [Nat.cast_ofNat] using he

lemma delta_pos : 0 < delta c := by
  have h : 0 < Real.log c.H := by linarith [d.log_lo]
  unfold delta; positivity

lemma stretch_lo : d.b.w 10000000000000000000 ≤ stretch c := by
  rw [stretch, ← Real.log_le_log_iff (d.b.p _) (Real.exp_pos _),Real.log_exp,d.b.w_log]
  have h : 0 < Real.log c.H := by linarith [d.log_lo]
  rw [delta, inv_mul_eq_div, le_div_iff₀ (by positivity), Case.Z]
  have hl : Real.log d.b.x ≤ Real.log c.H := by linarith [d.log_eq,d.big]
  push_cast
  have hu := mul_le_mul_of_nonneg_right d.log_lo (sq_nonneg (Real.log c.H))
  have hv := mul_le_mul_of_nonneg_right hl h.le
  nlinarith only [hu,hv,sq_nonneg (Real.log c.H)]

lemma shift {p : ℕ} (hp : p.Prime) (hle : p ≤ c.p) :
    Real.exp (delta c * Real.log p) ≤ 25/24 := by
  have h : 0 < Real.log c.H := by linarith [d.log_lo]
  have ht : delta c * Real.log p ≤ 1/25 := by
    rw [delta,inv_mul_eq_div,div_le_iff₀ (by positivity)]
    have he := Real.log_le_log (Nat.cast_pos.mpr hp.pos) (Nat.cast_le.mpr hle)
    linarith [d.log_prime]
  rw [← inv_le_inv₀ (by norm_num) (Real.exp_pos _), ← Real.exp_neg]
  exact le_trans (by linarith) (Real.add_one_le_exp _)

lemma radius_pos {p : ℕ} (hp : p.Prime) : 0 ≤ radius c p := by
  unfold radius
  have h := hp.pos
  split <;> positivity

lemma radius_le {p : ℕ} (hp : p.Prime) (hle : p ≤ c.p) : radius c p ≤ 4/5 := by
  have hu : (if p=c.p then 3/5 else (Real.sqrt p)⁻¹) ≤ (3:ℝ)/4 := by
    split
    · norm_num
    rw [inv_le_comm₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hp.pos)) (by norm_num),
      Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]
    have ht : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
    linarith
  exact (mul_le_mul hu (d.shift hp hle) (Real.exp_pos _).le (by norm_num)).trans (by norm_num)
end Room
end TriangleRv01.Low
