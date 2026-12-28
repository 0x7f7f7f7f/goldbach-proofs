import Conjectures.TriangleLogSaving.Rv01.CRowRegion

noncomputable section
namespace TriangleRv01.Low
open Osc Finset PrimeRows Real MeasureTheory
open scoped Classical
variable {c : Case}

lemma harmonic_band {a b v : ℝ} (hv : 0 ≤ v) (hb : b ≤ v) :
    (∑ r ∈ c.band a b, (r:ℝ)⁻¹) ≤ 1 + v := by
  let n := ⌊Real.exp v⌋₊
  have hn : 0 < n := Nat.floor_pos.mpr (Real.one_le_exp hv)
  have hs : c.band a b ⊆ Finset.Icc 1 n := by
    intro r hr
    obtain ⟨hp,_,_,_,hr⟩ := band_mem.mp hr
    exact mem_Icc.mpr ⟨hp,Nat.le_floor
      ((Real.log_le_iff_le_exp (Nat.cast_pos.mpr hp)).mp (hr.trans hb))⟩
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans ?_
  have hh := harmonic_le_one_add_log n
  rw [harmonic_eq_sum_Icc] at hh
  push_cast at hh
  exact hh.trans (add_le_add le_rfl ((Real.log_le_iff_le_exp
    (Nat.cast_pos.mpr hn)).mpr (Nat.floor_le (Real.exp_pos _).le)))

namespace Setup
variable (e : Setup c)

lemma cost_le {u v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ c.H) :
    ∑ m ∈ e.rows u v, (e.rise m)^2 ≤ 25/16*(1+v) := by
  rw [e.rows_cost hv']
  refine le_trans ?_ (mul_le_mul_of_nonneg_right e.mass_le (by positivity))
  rw [mass,Finset.sum_mul]
  exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (harmonic_band hv
    (sub_le_self v (shift_nn c k))) (by positivity)

lemma axes_subset {u v : ℝ} {s : Finset ℕ} (hs : s ⊆ Many.axes e.q c.K)
    (hl : ∀ m ∈ s, u ≤ Real.log m) (hr : ∀ m ∈ s, Real.log m ≤ v) :
    s ⊆ e.rows u v := by
  intro m hm
  obtain ⟨hp,hk,hf⟩ := Many.axes_mem.mp (hs hm)
  exact e.rows_mem.mpr ⟨hp.le,hk,hf,hl m hm,hr m hm⟩

lemma axes_log {m : ℕ} (hm : m ∈ Many.axes e.q c.K) : Real.log m ≤ c.H := by
  obtain ⟨hp,hk,_⟩ := Many.axes_mem.mp hm
  exact Real.log_le_log (Nat.cast_pos.mpr (zero_lt_one.trans hp)) (Nat.cast_le.mpr hk)

variable (d : Room c)
include d

lemma total_cost : ∑ m ∈ Many.axes e.q c.K, (e.rise m)^2 ≤ 2*c.H := by
  have hs := e.axes_subset (u:=0) (Subset.refl _) (fun r _ => Real.log_natCast_nonneg _)
    (fun _ hm => e.axes_log hm)
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)).trans
    ((e.cost_le d.H_pos.le le_rfl).trans ?_)
  linarith only [d.H_large]

lemma left_cost : ∑ m ∈ e.left, (e.rise m)^2 ≤ d.b.w 20 := by
  have hs := e.axes_subset (u:=0) (v:=start c) (s:=e.left) (filter_subset _ _)
    (fun r _ => Real.log_natCast_nonneg _) (fun _ hm => (mem_filter.mp hm).2.le)
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)).trans
    ((e.cost_le d.start_pos.le (d.inside.trans d.finish_lt.le)).trans ?_)
  exact d.b.mul_le (d.rich.num (by norm_num))
    (d.b.add_le d.b.w0.ge d.start_le (k:=7) (by decide) le_rfl)
    (by have := d.start_pos; positivity) (by decide)

lemma right_cost (sv : c.SieveLaw) :
    ∑ m ∈ e.right, (e.rise m)^2 ≤ d.b.w 20 := by
  have hs := e.axes_subset (u:=finish c) (v:=c.H) (s:=e.right) (filter_subset _ _)
    (fun _ hm => (mem_filter.mp hm).2.le) (fun _ hm => e.axes_log (mem_filter.mp hm).1)
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)).trans ?_
  have hh := integrate_layers e sv d.inside d.finish_lt.le le_rfl (B:=1)
    (f:=fun _ => (1:ℝ)) continuous_const zero_le_one (by simp)
    (by intro x _ y _;simp [abs_nonneg])
  simp only [smul_eq_mul,mul_one,intervalIntegral.integral_const,
    Real.norm_eq_abs,one_mul] at hh
  have he := (le_abs_self _).trans hh
  have hm : 0 ≤ e.mass := zero_le_one.trans e.one_mass
  have hp := (d.tiny sv).trans sv.densHi
  have h₁ := mul_le_of_le_one_right hm hp
  have h₂ := mul_le_of_le_one_right hm sv.densHi
  have hz : 0 ≤ c.Z := zero_le_one.trans d.zlo
  have h₃ := mul_le_mul_of_nonneg_right (h₂.trans e.mass_le) hz
  refine le_trans (b:=2+4*c.Z) ?_ ?_
  · unfold finish at he ⊢
    linarith only [he,h₁,h₃,hz,e.mass_le]
  exact d.b.add_le d.b.w2
    (d.b.mul_le (d.rich.num (by norm_num)) d.zhi hz (k:=4) le_rfl) (by decide) (by decide)

end Setup
end TriangleRv01.Low
