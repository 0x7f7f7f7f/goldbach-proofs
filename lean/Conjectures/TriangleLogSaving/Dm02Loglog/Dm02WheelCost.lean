import Conjectures.TriangleLogSaving.Dm02Loglog.Dm02SieveError
import Conjectures.TriangleLogSaving.Dm02Loglog.Dm02Progression

/-! 公差取小模数最小公倍数的平方时，约化模数所需的计数坐标有精确的渐近上界。 -/

open Finset Real Filter Topology
namespace DM02
noncomputable section

variable {D Y n q : ℕ} {η c δ : ℝ}

def wheelPool (D Y : ℕ) := modulusPool D Y Y.lcmUpto

def poolCost (D Y : ℕ) := ∑ q ∈ wheelPool D Y, q

theorem wheel_reduce (hy : 0 < Y) (hd : q ∈ Icc 1 D) :
    reduceMod (wheelStep Y) q ∈ wheelPool D Y :=
  reduce_mem hy (fun _ h => Finset.dvd_lcm (f:=id) h) hd

theorem wheel_divisor (hn : n ∈ wheelPool D Y) (hq : q ∈ n.divisors) :
    q ∈ wheelPool D Y := by
  have hp := Nat.pos_of_mem_divisors hq
  have hu := Nat.divisor_le hq
  rcases mem_union.mp hn with h|h
  · exact mem_union_left _ (mem_Icc.mpr ⟨hp,hu.trans (mem_Icc.mp h).2⟩)
  · obtain ⟨h,hc⟩ := mem_filter.mp h
    exact mem_union_right _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp,hu.trans (mem_Icc.mp h).2⟩,
      hc.of_dvd_right (Nat.mem_divisors.mp hq).1⟩)

theorem ap_degree_cost (D : ℕ) (hy : 0 < Y) :
    apDegree D (wheelStep Y) ≤ poolCost D Y := by
  have hs : apOrders D (wheelStep Y) ⊆ wheelPool D Y := by
    intro q hq
    obtain ⟨d,hd,hqd⟩ := mem_biUnion.mp hq
    exact wheel_divisor (wheel_reduce hy hd) hqd
  exact (sum_le_sum (s:=apOrders D (wheelStep Y)) fun n _ =>
    Nat.totient_le n).trans (sum_le_sum_of_subset hs)

theorem pool_cost_le (D Y : ℕ) : poolCost D Y ≤ D/Y*D + coprimeSum (wheelStep Y) D := by
  let s := Icc 1 (D/Y)
  let t := coprimeSet (wheelStep Y) D
  have he : wheelPool D Y = s ∪ t := rfl
  have hs : ∑ q ∈ s, q ≤ D/Y*D := calc
    _ ≤ ∑ _ ∈ s, D := sum_le_sum fun _ h => (mem_Icc.mp h).2.trans (Nat.div_le_self D Y)
    _ = D/Y*D := by simp [s]
  rw [poolCost,he]
  have h : (∑ n ∈ s ∪ t, n) + (∑ n ∈ s ∩ t, n) = (∑ n ∈ s, n) + ∑ n ∈ t, n :=
    sum_union_inter
  exact (Nat.le.intro h).trans (Nat.add_le_add_right hs _)

theorem pool_cost_small (he : 0 < η) (hδ : 0 < δ) :
    ∀ᶠ D : ℕ in atTop, (↑(D/cut η D:ℕ):ℝ)*D*log (log D) ≤ δ*D^2 := by
  filter_upwards [loglog_vs_cut he hδ] with D h
  have ht : (↑(D/cut η D:ℕ):ℝ)*cut η D ≤ D := by
    exact_mod_cast Nat.div_mul_le_self D (cut η D)
  linarith [mul_le_mul_of_nonneg_right ht (show 0 ≤ δ*D by positivity),
    mul_le_mul_of_nonneg_left h (show 0 ≤ (↑(D/cut η D:ℕ):ℝ)*D by positivity)]

theorem pool_cost_asymptotic (he : 0 < η) (hu : η ≤ 1/4) (hc : eulerFactor/2 < c) :
    ∀ᶠ D : ℕ in atTop, (poolCost D (cut η D):ℝ)*log (log D) ≤ c*D^2 := by
  let δ := (c-eulerFactor/2)/3
  have hp : 0 < δ := by unfold δ; linarith
  have hd := (cut_density he (by linarith)).eventually_lt_const
    (show eulerFactor < eulerFactor+δ by linarith)
  filter_upwards [cut_step_le he hu,loglogD_top.eventually_ge_atTop 0,pool_cost_small he hp,
    mass_uniform hp,hd] with D hM hl hs hm h
  let M := wheelStep (cut η D)
  have hn : M ≤ D^4 := hM.trans (Nat.le_self_pow (by decide) _)
  have h1 := (abs_le.mp (hm M (wheel_pos _) hn)).2
  have h2 := Nat.cast_le (α:=ℝ) |>.mpr (pool_cost_le D (cut η D))
  rw [Nat.cast_add,Nat.cast_mul] at h2
  have h3 := mul_le_mul_of_nonneg_right h.le (sq_nonneg (D:ℝ))
  have h4 : (eulerFactor/2+δ/2+δ+δ)*(D:ℝ)^2 ≤ c*D^2 :=
    mul_le_mul_of_nonneg_right (by unfold δ; linarith) (sq_nonneg _)
  change _ - _ * (_ * proportion (wheelStep (cut η D))) ≤ _ at h1
  linarith [mul_le_mul_of_nonneg_right h2 hl]

theorem exists_step_degree (hc : eulerFactor/2 < c) :
    ∀ᶠ D : ℕ in atTop, ∃ M : ℕ, 0 < M ∧ M ≤ D ∧
      (apDegree D M:ℝ)*log (log D) ≤ c*D^2 := by
  have he : (0:ℝ) < 1/4 := by norm_num
  filter_upwards [pool_cost_asymptotic he le_rfl hc,cut_step_le he le_rfl,
    (cut_top he).eventually_gt_atTop 0,loglogD_top.eventually_ge_atTop 0] with D h hd hy hl
  exact ⟨_,wheel_pos _,hd,
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (ap_degree_cost D hy)) hl).trans h⟩

end
end DM02
