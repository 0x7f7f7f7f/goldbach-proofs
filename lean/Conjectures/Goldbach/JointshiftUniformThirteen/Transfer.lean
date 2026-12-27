import Conjectures.Goldbach.JointshiftUniformThirteen.Root
import Conjectures.Goldbach.JointshiftUniformThirteen.Finish

/-!
Pass from the weighted sieve on reflected primes to ordinary counts.
The normalization costs a factor of two in the opposite direction because
the sampling scale has both orientations of the prime pair.

The reflection argument follows the corresponding estimate of
fchvvjchvccj-cmyk and the Goldbach-Proofs contributors in RoughShiftUniformCost,
part 9, revision 0487b37fc9d8e18bc1b8d7e0cb72875ecf33197a (Apache-2.0).
-/
noncomputable section
open Finset Filter Real
open UniformCostResearch.RoughShift
open WangSieve Dyadic2k.RI
open WuChen.Peel (I I_nn)
open scoped Classical

namespace J13

private lemma keep_rough {N m : ℕ} (hn : 2 ≤ N) (hm : m ∈ rough N) :
    I N m 0.1618 = 1 := by
  have hx : 1 < (N:ℝ) := by exact_mod_cast hn
  have he := Real.rpow_lt_rpow_of_exponent_lt hx
    (show (0.1618:ℝ) < 50/309 by norm_num)
  have hpos := (rough_range hm).1
  unfold I sieveSetIndicator
  refine ite_eq_left ?_
  intro q hq hdiv
  obtain ⟨hp,_,_,hle⟩ := primeSet_mem.mp hq
  have hh := (mem_filter.mp hm).2 q (Nat.mem_primeFactors.mpr ⟨hp,hdiv,by omega⟩)
  linarith only [he,hh,hle]

private def interiorSet (u : Band) (N : ℕ) :=
  (reflected N).filter fun (m : ℕ) => u.A * (N:ℝ) ≤ m ∧ (m:ℝ) ≤ u.B*N

private def retained (u : Band) (N : ℕ) := interiorSet u N ∩ center N

private theorem retained_count (u : Band) {N : ℕ} (hn : 2 ≤ N) :
    (interiorSet u N).card ≤ (retained u N).card + 100000 := by
  let T := interiorSet u N \ center N
  have hs {m : ℕ} (hm : m ∈ T) := (mem_sdiff.mp hm).1
  have hd : T ⊆ reflected N := fun _ hm => (mem_filter.mp (hs hm)).1
  have ht : ∀ m ∈ T, m < trimEnd N := by
    intro m hm
    have hr := (mem_filter.mp (hs hm)).2.2
    have hh : 1000 * m ≤ 999 * N := by
      exact_mod_cast (show 1000 * (m:ℝ) ≤ 999 * (N:ℝ) by
        linarith only [hr, mul_le_mul_of_nonneg_right u.right
          (Nat.cast_nonneg (α:=ℝ) N), Nat.cast_nonneg (α:=ℝ) N])
    unfold trimEnd
    omega
  have he := large_divisors hd ht (fun _ hm => (mem_sdiff.mp hm).2)
  have hcov : interiorSet u N ⊆ retained u N ∪ T := by
    intro m hm
    by_cases h : m ∈ center N
    · exact mem_union_left _ (mem_inter.mpr ⟨hm,h⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨hm,h⟩)
  exact (card_le_card hcov).trans ((card_union_le _ _).trans (Nat.add_le_add_left he _))

private def total (u : Band) (N : ℕ) :=
  ∑ p ∈ WinCount.pool u N, log p * I N (N-p) 0.1618

private theorem weighted_count (u : Band) {N : ℕ} (hn : 2 ≤ N)
    (hl : 10000 * log 100000 ≤ log N) :
    ((retained u N).card:ℝ) * (0.9999 * log N) ≤ total u N := by
  have range_ok {m : ℕ} (hm : m ∈ retained u N) : 2 ≤ m ∧ m < N :=
    rough_range (mem_filter.mp (center_reflect (mem_inter.mp hm).2)).1
  have hinj : Set.InjOn (fun m => N-m) ↑(retained u N) := by
    intro m hm m' hm' hh
    have := range_ok hm
    have := range_ok hm'
    dsimp at hh
    omega
  have hsub : (retained u N).image (fun m => N-m) ⊆ WinCount.pool u N := by
    intro p hp
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hp
    obtain ⟨hi,hc⟩ := mem_inter.mp hm
    obtain ⟨hr,hlow,hu⟩ := mem_filter.mp hc
    have hrg := range_ok hm
    refine WinCount.mem_pool.mpr ⟨⟨hlow,by omega,?_⟩,(mem_filter.mp hr).2,hu⟩
    rw [Nat.sub_sub_self hrg.2.le]
    exact (mem_filter.mp hi).2
  unfold total
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hsub
    (f := fun p : ℕ => log p * I N (N-p) 0.1618)
    (fun p _ _ => mul_nonneg (Real.log_natCast_nonneg _) (I_nn ..)))
  rw [sum_image hinj,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun m hm => ?_
  have hrg := range_ok hm
  obtain ⟨hr,hp,_⟩ := mem_filter.mp (mem_inter.mp hm).2
  rw [Nat.sub_sub_self hrg.2.le,keep_rough hn (mem_filter.mp hr).1,mul_one]
  have hpos : 0 < ((N-m:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hrg.2)
  have hh : (N:ℝ) ≤ 100000 * ((N-m:ℕ):ℝ) := by exact_mod_cast hp.le
  have hx := log_le_log (Nat.cast_pos.mpr (by omega : 0 < N)) hh
  rw [log_mul (by norm_num) hpos.ne'] at hx
  linarith only [hl,hx]

private theorem band_bound (u : Band) : ∀ᶠ N : ℕ in atTop, Even N →
    (((reflected N).filter fun (m : ℕ) => u.A*(N:ℝ) ≤ m ∧ (m:ℝ) ≤ u.B*N).card:ℝ)
      ≤ 3.599 * (u.B-u.A) * scale N := by
  have hlen := u.len_pos
  have hv := WinCount.volume_upper u (c:=1.0001*(u.B-u.A)) (by linarith)
  have ht := (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (10000 * log 100000)
  filter_upwards [WindowSieve.Price.rough_upper u,hv,ht,WindowSieve.ratio_bounds u,
    scale_large twins_pos (10^16) (by norm_num),eventually_ge_atTop 2]
      with N h hvol hlog hr hs hn he
  have hp : 0 < (N:ℝ) := Nat.cast_pos.mpr (by omega)
  have hl : 0 < log N := log_pos (by exact_mod_cast hn)
  have hy : 0 ≤ scale N := (by norm_num : (0:ℝ) ≤ 10^16).trans hs
  have hb : 0 ≤ base N := by linarith only [scale_log hn,mul_nonneg hy hl.le]
  have hup : WindowSieve.ratio u N * total u N ≤ 7.194 * base N := h he
  have hupper := mul_le_mul_of_nonneg_right hup (WindowSieve.volume_nn u N)
  rw [mul_right_comm,hr.2.2,mul_comm (N:ℝ)] at hupper
  have hz := hupper.trans (mul_le_mul_of_nonneg_left hvol (by positivity))
  have hlow := mul_le_mul_of_nonneg_right (weighted_count u hn hlog) hp.le
  have hm : ((retained u N).card:ℝ) ≤ 3.598 * (u.B-u.A) * scale N := by
    apply le_of_mul_le_mul_right _ (mul_pos hl hp)
    have heq := congrArg (fun x : ℝ => x * (u.B-u.A) * N) (scale_log hn)
    linarith only [hz,hlow,heq,mul_nonneg (mul_nonneg hb hlen.le) hp.le]
  have hexc : ((interiorSet u N).card:ℝ) ≤ ((retained u N).card:ℝ) + 100000 := by
    exact_mod_cast retained_count u hn
  have hh := mul_le_mul u.wide hs (by norm_num) hlen.le
  change ((interiorSet u N).card:ℝ) ≤ _
  linarith only [hm,hexc,hh]

theorem sampling : ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N → Built N (bad N) 13 :=
  finish band_bound

end J13
end
