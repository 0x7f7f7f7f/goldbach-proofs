import Conjectures.TriangleLogSaving.Rv01.CSharp

noncomputable section
namespace TriangleRv01.Low.Setup
open Finset Osc Real
open scoped Classical
variable {c : Case} (e : Setup c)

def pin : Small c := ⟨c.p,e.p_mem⟩

def boost (i : Index c) :=
  ((if e.q=c.p then e.α else 0) * Real.sqrt c.p)^(i e.pin).val

def localMass (i : Index c) := ∏ l : Small c, e.β l.val ^ (i l).val

lemma boost_nn (i : Index c) : 0 ≤ e.boost i := by
  have h := e.range.1
  unfold boost
  split <;> positivity

lemma mass_nn (i : Index c) : 0 ≤ e.localMass i :=
  prod_nonneg (fun _ _ => pow_nonneg (e.β_nn _) _)

lemma mass_one (i : Index c) : e.localMass i ≤ 1 :=
  prod_le_one₀ (fun _ _ => pow_nonneg (e.β_nn _) _)
    (fun l _ => pow_le_one₀ (e.β_nn _) ((e.β_bound (Many.prime l)).trans (by norm_num)))

lemma mass_from_boost (i : Index c) :
    e.localMass i = e.boost i / Real.sqrt (Many.part i) := by
  have he : ∀ l : Small c, e.β l * Real.sqrt l =
      if l = e.pin then (if e.q=c.p then e.α else 0) * Real.sqrt c.p else 1 := by
    intro l
    by_cases h : l = e.pin
    · subst l
      simp [β,pin]
    have ht : l.val ≠ c.p := fun he => h (Subtype.ext he)
    rw [β,ite_eq_right ht,Many.decay,
      inv_mul_cancel₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Many.prime l).pos)).ne',
      ite_eq_right h]
  rw [eq_div_iff (Real.sqrt_pos.mpr (Many.part_pos' _)).ne',localMass,
    Many.part_sqrt_prod,← Finset.prod_mul_distrib]
  simp_rw [← mul_pow,he]
  rw [prod_eq_single e.pin]
  · simp [boost]
  · intro l _ hl
    rw [ite_eq_right hl,one_pow]
  simp

lemma term_eq (x : Point c) (s : ℝ) (i : Index c) :
    (e.main.full x).term s i = (e.localMass i:ℂ) *
      cis (Many.pitch (e.theta x) i - (e.center+s) * Real.log (Many.part i)) := by
  rw [main,e.term_tape,localMass,Complex.ofReal_prod,Many.pitch,Many.part_log_sum,
    Finset.mul_sum,← Finset.sum_sub_distrib,cis_sum,← Finset.prod_mul_distrib]
  exact prod_congr rfl (fun l _ => by rw [e.atom_core,Complex.ofReal_pow])

lemma term_choir (x : Point c) (s : ℝ) (i : Index c) :
    (e.main.full x).term s i = (e.boost i:ℂ) *
      (Many.choir c.p (depth c) (e.theta x)).term (e.center+s) i := by
  rw [e.term_eq,e.mass_from_boost,Complex.ofReal_div,Many.choir_term]
  ring

end TriangleRv01.Low.Setup

namespace TriangleRv01.Low
open Finset Osc
variable {c : Case} {i : Index c} {r : ℕ}

def padded (i : Index c) := Many.encode c.p c.K (Many.part i)

lemma label_le (hr : 0 < r) (hi : i ∈ held c r) : Many.part i ≤ c.K :=
  (Nat.le_mul_of_pos_left _ hr).trans (held_mem.mp hi).2

lemma padded_part (hr : 0 < r) (hi : i ∈ held c r) : Many.part (padded i) = Many.part i :=
  (Many.encode_part (label_le hr hi)).trans (Many.smooth_part _)

lemma padded_val (hr : 0 < r) (hi : i ∈ held c r) (l : Small c) :
    (padded i l).val = (i l).val :=
  (Many.encode_val (label_le hr hi) l).trans (Many.part_fact i l)

lemma padded_pitch (hr : 0 < r) (hi : i ∈ held c r) (f : Many.Tune) :
    Many.pitch f (padded i) = Many.pitch f i :=
  sum_congr rfl fun l _ => by rw [padded_val hr hi l]

lemma padded_choir (hr : 0 < r) (hi : i ∈ held c r) (f : Many.Tune) (s : ℝ) :
    (Many.choir c.p c.K f).term s (padded i) =
      (Many.choir c.p (depth c) f).term s i := by
  rw [Many.choir_term,Many.choir_term,padded_part hr hi,padded_pitch hr hi]

lemma padded_Icc (hr : 0 < r) (hi : i ∈ held c r) :
    r*Many.part (padded i) ∈ Icc 1 c.K := by
  rw [padded_part hr hi]
  exact mem_Icc.mpr ⟨Nat.mul_pos hr (Many.part_pos i),(held_mem.mp hi).2⟩

end TriangleRv01.Low
