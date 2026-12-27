import Conjectures.GaussianBeal.QuarticEleven.CandidatesMasks

-- Adapted to exponent eleven from rtchou67, GaussianBeal.QuarticNineteen.CandidatesCore.

namespace GQ11.Candidates

private def picks : ℕ → ℕ → ℕ → List ℕ
  | 0, s, n => if n = 0 then [] else [s]
  | k+1, s, n =>
      if n = 0 then [] else
        picks k s (n % 2^(2^k)) ++ picks k (s + 2^k) (n >>> (2^k))

private theorem picks_mem (k s n i : ℕ) (hi : i < 2^k) (hb : n.testBit i = true) :
    s+i ∈ picks k s n := by
  induction k generalizing s n i with
  | zero =>
      have hn : n ≠ 0 := by intro h; simp [h] at hb
      have hi' : i = 0 := by simpa using hi
      simp [picks, hi', hn]
  | succ k ih =>
      have hn : n ≠ 0 := by intro h; simp [h] at hb
      rw [picks, if_neg hn, List.mem_append]
      rw [pow_succ] at hi
      by_cases hl : i < 2^k
      · left
        have ht : (n % 2^(2^k)).testBit i = true := by
          rw [Nat.testBit_mod_two_pow, decide_eq_true hl, Bool.true_and, hb]
        exact ih s _ i hl ht
      · right
        have he : 2^k + (i - 2^k) = i := by omega
        have ht : (n >>> (2^k)).testBit (i-2^k) = true := by
          rw [Nat.testBit_shiftRight, he, hb]
        have hh := ih (s+2^k) _ (i-2^k) (by omega) ht
        rw [Nat.add_assoc, he] at hh
        exact hh

def grid : List G := (List.range 289).map point

theorem grid_index (z : G) (hz : N z ≤ 68) : ∃ i, i < 289 ∧ point i = z := by
  rw [N, GaussianInt.natAbs_norm_eq] at hz
  have hr : z.re.natAbs ≤ 8 := by nlinarith
  have hi : z.im.natAbs ≤ 8 := by nlinarith
  refine ⟨(z.re+8).toNat * 17 + (z.im+8).toNat, by omega, ?_⟩
  apply Zsqrtd.ext <;> simp only [point] <;> omega

theorem mem_grid (z : G) (hz : N z ≤ 68) : z ∈ grid := by
  obtain ⟨i,hi,he⟩ := grid_index z hz
  exact List.mem_map.mpr ⟨i,List.mem_range.mpr hi,he⟩

def ms (z : G) : List G := (picks 9 0 (live z)).map point

theorem mem_ms (z m u : G) (hm : N m ≤ 68) (hu : u^2 = m^3 + z) :
    m ∈ ms z := by
  obtain ⟨i,hi,he⟩ := grid_index m hm
  subst m
  have h := picks_mem 9 0 (live z) i (by omega) (live_bit i hi z u hu)
  rw [Nat.zero_add] at h
  exact List.mem_map.mpr ⟨i,h,rfl⟩

def reps (t : G) : List G :=
  grid.filter fun z =>
    let w := z * star t
    decide (0 ≤ w.re ∧ w.re < t.norm ∧ 0 ≤ w.im ∧ w.im < t.norm)

theorem mem_reps (z t : G) (ht : N t ≤ 33) (h : Rep z t) : z ∈ reps t := by
  have hlt : (z * star t).norm < 2 * t.norm * t.norm := by
    rw [Zsqrtd.norm_def]
    nlinarith [mul_self_lt_mul_self h.1.1 h.1.2,
      mul_self_lt_mul_self h.2.1 h.2.2]
  rw [Zsqrtd.norm_mul, Zsqrtd.norm_conj] at hlt
  have hz := lt_of_mul_lt_mul_right hlt (GaussianInt.norm_nonneg t)
  have hz' : N z ≤ 68 := by
    unfold N at *
    have := GaussianInt.norm_nonneg z
    omega
  exact List.mem_filter.mpr ⟨mem_grid z hz', decide_eq_true ⟨h.1.1,h.1.2,h.2⟩⟩

def quot (x t : G) : G :=
  let z := x * star t
  ⟨z.re / t.norm, z.im / t.norm⟩

theorem quot_eq {x t y : G} (ht : t ≠ 0) (h : x = t * y) : quot x t = y := by
  have hn : t.norm ≠ 0 := mt GaussianInt.norm_eq_zero.mp ht
  have he : x * star t = y * (t.norm : G) := by
    rw [h, mul_comm t y, mul_assoc, Zsqrtd.norm_eq_mul_conj]
  unfold quot
  rw [he]
  apply Zsqrtd.ext <;>
    simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast,
      mul_zero, add_zero, zero_add, Int.mul_ediv_cancel _ hn]

private def signs (n : ℕ) : List ℤ :=
  if n = 0 then [0] else [n, -(n : ℤ)]

private theorem mem_signs (a : ℤ) : a ∈ signs a.natAbs := by
  unfold signs
  split <;> simp only [List.mem_cons, List.not_mem_nil] <;> omega

private def rootCoord (z : G) (s : ℤ) : ℕ :=
  Nat.sqrt (((Nat.sqrt (N z) : ℤ) + s).toNat / 2)

private theorem rootCoord_eq (u : G) (s a : ℤ) (h : u.norm + s = 2*(a*a)) :
    rootCoord (u^2) s = a.natAbs := by
  have hn : N (u^2) = N u * N u := by
    rw [pow_two, N, Zsqrtd.norm_mul, Int.natAbs_mul] <;> rfl
  have hc : (2*(a*a)).toNat / 2 = a.natAbs*a.natAbs := by
    rw [← Int.natAbs_mul]
    have := mul_self_nonneg a
    omega
  rw [rootCoord, hn, Nat.sqrt_eq, N, GaussianInt.abs_natCast_norm, h, hc, Nat.sqrt_eq]

def roots (z : G) : List G :=
  ((signs (rootCoord z z.re)).flatMap fun r =>
    (signs (rootCoord z (-z.re))).map fun s => (⟨r,s⟩ : G)).filter fun u => decide (u^2 = z)

theorem mem_roots (z u : G) (h : u^2 = z) : u ∈ roots z := by
  subst z
  have hr : rootCoord (u^2) (u^2).re = u.re.natAbs := by
    apply rootCoord_eq
    rw [Zsqrtd.norm_def, pow_two, Zsqrtd.re_mul]
    ring
  have hi : rootCoord (u^2) (-(u^2).re) = u.im.natAbs := by
    apply rootCoord_eq
    rw [Zsqrtd.norm_def, pow_two, Zsqrtd.re_mul]
    ring
  unfold roots
  rw [hr, hi]
  exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨u.re, mem_signs _,
    List.mem_map.mpr ⟨u.im, mem_signs _, rfl⟩⟩, decide_eq_true rfl⟩

end GQ11.Candidates
