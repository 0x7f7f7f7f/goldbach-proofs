import Conjectures.TriangleLogSaving.Rv01.CWingFlat

noncomputable section
namespace TriangleRv01.Low
open Finset Osc Complex
open scoped Classical ComplexConjugate
variable {c : Case}

def beam (z s : ℂ) (k : Bool) (t : ℝ) := chirp z t * flatFac t s k

lemma beam_norm {z s : ℂ} (hz : z.re ≤ 4) (hs : ‖s‖ = 1) (k : Bool)
    {t : ℝ} (ht : t ∈ Osc.interval) : ‖beam z s k t‖ ≤ Real.exp 4 := by
  rw [beam,norm_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (chirp_bound hz _ ht)
  cases k
  · simp [flatFac]
  simpa only [flatFac,ite_true,norm_mul,hs,one_mul,Complex.norm_real,
    Real.norm_of_nonneg ht.1] using ht.2

lemma beam_tame {z s : ℂ} {H : ℝ} (hH : 0 < H) (hz : z.re ≤ 4) (hn : ‖z‖ ≤ 30*H)
    (hs : ‖s‖ = 1) (k : Bool) : Tame 1 ((1+30*H)*Real.exp 4) (beam z s k) := by
  cases k
  · have hb : 0 ≤ (1+30*H)*Real.exp 4 := by positivity
    refine ⟨hb,?_,?_,?_⟩
    · unfold beam chirp; simp only [flatFac,Bool.false_eq_true,ite_false,mul_one];fun_prop
    · intro t ht
      exact (beam_norm hz hs _ ht).trans
        (le_mul_of_one_le_left (Real.exp_pos _).le (by linarith))
    intro t ht u hu
    simp only [beam,flatFac,Bool.false_eq_true,ite_false,mul_one,one_mul]
    exact (chirp_lip hz hn ht hu).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by linarith) (Real.exp_pos _).le) (abs_nonneg _))
  have he : beam z s true = fun t => s*t*chirp z t := by
    ext1 t
    simp only [beam,flatFac,ite_true,mul_comm]
  rw [he]
  exact probe_tame hz hn le_rfl hs

lemma Prefix.twist {D : Type} [Fintype D] {a : D → ℂ} {n : D → ℕ} {B : ℝ}
    (h : Prefix n a B) {z : ℂ} (hz : ‖z‖=1) :
    Prefix n (fun i => z * a i) B := by
  intro t
  simp only [← mul_ite_zero _ z,← Finset.mul_sum,norm_mul,hz,one_mul]
  exact h _

lemma Prefix.bar {D : Type} [Fintype D] {a : D → ℂ} {n : D → ℕ} {B : ℝ}
    (h : Prefix n a B) : Prefix n (fun i => conj (a i)) B := by
  intro t
  have he := h t
  rw [← Complex.norm_conj] at he
  simpa only [map_sum,apply_ite (starRingEnd ℂ),map_zero] using he

namespace Room
variable (d : Room c)
include d

lemma beam_cost : 31 * Real.exp 4 ≤ d.b.w 1 := by
  have he : Real.exp 4 = Real.exp 1 ^ 4 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [he]
  have hh := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 4
  exact d.rich.num (by linarith only [hh])

lemma beam_bound {z s : ℂ} (hz : z.re ≤ 4) (hn : ‖z‖ ≤ 30*c.H) (hs : ‖s‖ = 1)
    (k : Bool) {r : ℕ} (hr : 0 < r) (hr' : r ≤ c.K) {a : Index c → ℂ}
    (ha : Prefix Many.part a (d.b.w 12)) (he : ∀ i, a i ≠ 0 → i ∈ held c r) :
    ‖∑ i, a i * beam z s k (freq c.H r - Real.log (Many.part i)/c.H)‖ ≤ d.b.w 18 := by
  let L := min (2*c.Z) (c.H-Real.log r)
  have hu : Real.log r ≤ c.H := Real.log_le_log (Nat.cast_pos.mpr hr) (Nat.cast_le.mpr hr')
  have hL : 0 ≤ L := le_min (by linarith [d.zlo]) (sub_nonneg.mpr hu)
  have h₁ : L/c.H ≤ freq c.H r := by
    refine (div_le_div_of_nonneg_right (min_le_right _ _) d.H_pos.le).trans_eq ?_
    rw [sub_div,div_self d.H_pos.ne',freq,loc]
  have h₂ : freq c.H r ≤ 1 := sub_le_self _ (div_nonneg (Real.log_natCast_nonneg _) d.H_pos.le)
  have hl : ∀ i, a i ≠ 0 → Real.log (Many.part i) ≤ L := by
    intro i hi
    obtain ⟨hi',hk⟩ := held_mem.mp (he i hi)
    have he' := Real.log_le_log (Nat.cast_pos.mpr (Nat.mul_pos hr (Many.part_pos i)))
      (Nat.cast_le.mpr hk)
    rw [Nat.cast_mul,Real.log_mul (Nat.cast_ne_zero.mpr hr.ne')
      (Nat.cast_ne_zero.mpr (Many.part_pos _).ne')] at he'
    exact le_min (d.kept (Many.smooth_part i) hi') (by unfold Case.H;linarith)
  let M := 31*Real.exp 4
  refine (d.weighted ha hL (min_le_left _ _) (by unfold M;positivity : 0 ≤ M)
    hl (fun t => beam z s k (freq c.H r - t/c.H)) ?_ ?_).trans
    (d.b.mul_le le_rfl d.beam_cost (by positivity) le_rfl)
  · intro t ht
    refine (beam_norm hz hs k (d.segment h₁ h₂ ht)).trans ?_
    unfold M
    rw [← mul_assoc]
    exact le_mul_of_one_le_left (Real.exp_pos _).le (by linarith [d.zlo])
  intro t u ht htu hu'
  have hh := (beam_tame d.H_pos hz hn hs k).lip _
    (d.segment h₁ h₂ ⟨ht,htu.trans hu'⟩) _ (d.segment h₁ h₂ ⟨ht.trans htu,hu'⟩)
  rw [one_mul,d.diff_shift _ htu] at hh
  refine hh.trans ?_
  have hp := d.H_pos
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (show 1+30*c.H ≤ 31*c.H by linarith [d.H_one]) (Real.exp_pos 4).le)
    (div_nonneg (sub_nonneg.mpr htu) hp.le)) ?_
  unfold M
  exact le_of_eq (by field_simp)

end Room
end TriangleRv01.Low
