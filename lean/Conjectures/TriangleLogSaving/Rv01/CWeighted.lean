import Conjectures.TriangleLogSaving.Rv01.CTranslate

noncomputable section
namespace TriangleRv01.Low
open Osc Finset Real
open scoped Classical
variable {c : Case} {i : Index c}

lemma Prefix.total {D : Type} [Fintype D] {n : D → ℕ} {a : D → ℂ} {B : ℝ}
    (h : Prefix n a B) : ‖∑ i, a i‖ ≤ B := by
  have ht : ∀ i, n i ≤ ∑ j, n j :=
    fun i => single_le_sum (f:=n) (fun _ _ => Nat.zero_le _) (mem_univ i)
  simpa only [ite_eq_left (ht _)] using h.below (∑ j, n j)

namespace Room
variable (d : Room c)
include d

lemma weighted {a : Index c → ℂ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {L M : ℝ} (h : Prefix Many.part a (d.b.w 12))
    (hL : 0 ≤ L) (hL' : L ≤ 2*c.Z) (hM : 0 ≤ M)
    (hs : ∀ i, a i ≠ 0 → Real.log (Many.part i) ≤ L)
    (F : ℝ → E) (hf : ∀ t ∈ Set.Icc (0:ℝ) L, ‖F t‖ ≤ 2*c.Z*M)
    (hl : ∀ s t, 0 ≤ s → s ≤ t → t ≤ L → ‖F s - F t‖ ≤ M*(t-s)) :
    ‖∑ i, a i • F (Real.log (Many.part i))‖ ≤ d.b.w 17*M := by
  refine (h.apply hL hM hs F hf hl).trans ?_
  rw [mul_comm M,← add_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (d.b.mul_le le_rfl (d.b.add_le d.twice_Z (hL'.trans d.twice_Z)
      (k:=5) le_rfl le_rfl) (by linarith) le_rfl) hM

lemma range_short {u : Tape c} {x : Point c} {s : ℝ}
    (hi : (u.short x).term s i ≠ 0) : Real.log (Many.part i) ≤ 2*c.Z := by
  apply d.kept (Many.smooth_part i)
  by_contra hh
  exact hi (by rw [u.short_term,ite_eq_right hh])

lemma late {r : ℕ} (hr : r ≤ c.K) (hl : finish c < Real.log r) (hp : 0 < r) :
    0 ≤ c.H - Real.log r ∧ c.H - Real.log r ≤ 2*c.Z ∧
    freq c.H r = (c.H-Real.log r)/c.H := by
  have hle : Real.log r ≤ c.H :=
    Real.log_le_log (Nat.cast_pos.mpr hp) (Nat.cast_le.mpr hr)
  unfold finish at hl
  exact ⟨sub_nonneg.mpr hle,by linarith,by rw [freq,loc,sub_div,div_self d.H_pos.ne']⟩

lemma start_freq {r : ℕ} (hr : 0 < r) (h : r < stop c) :
    2*c.Z/c.H ≤ freq c.H r ∧ freq c.H r ≤ 1 := by
  have hr' := (d.before hr).mp h
  unfold finish at hr'
  rw [freq,loc]
  exact ⟨by rw [le_sub_iff_add_le,← add_div,div_le_one d.H_pos];linarith,
    sub_le_self _ (div_nonneg (Real.log_natCast_nonneg _) d.H_pos.le)⟩

lemma segment {v L : ℝ} (hv : L/c.H ≤ v) (hu : v ≤ 1)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) L) : v-t/c.H ∈ Osc.interval :=
  ⟨sub_nonneg.mpr ((div_le_div_of_nonneg_right ht.2 d.H_pos.le).trans hv),
   (sub_le_self _ (div_nonneg ht.1 d.H_pos.le)).trans hu⟩

lemma diff_shift (v : ℝ) {s t : ℝ} (h : s ≤ t) :
    |v-s/c.H-(v-t/c.H)| = (t-s)/c.H := by
  rw [sub_sub_sub_cancel_left,← sub_div,abs_of_nonneg
    (div_nonneg (sub_nonneg.mpr h) d.H_pos.le)]

lemma shift_lip {L v B : ℝ} {F : ℝ → Vec} (hf : Tame 1 B F)
    (hv : L/c.H ≤ v) (hu : v ≤ 1) (w : Vec)
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ L) :
    ‖F (v-s/c.H) - w - (F (v-t/c.H) - w)‖ ≤ B/c.H * (t-s) := by
  rw [sub_sub_sub_cancel_right]
  refine (hf.lip _ (d.segment hv hu ⟨hs,hst.trans ht⟩) _
    (d.segment hv hu ⟨hs.trans hst,ht⟩)).trans_eq ?_
  rw [one_mul,d.diff_shift v hst]
  ring

end Room

namespace Setup
variable {d : Room c} {e : Setup c} {x : Point c}

lemma component_support {j : ℝ} {r : ℕ} (hr : 0 < r)
    (hi : e.component x j r i ≠ 0) (d : Room c) :
    Real.log (Many.part i) ≤ 2*c.Z ∧ Real.log (Many.part i) ≤ c.H-Real.log r := by
  obtain ⟨hk,hk'⟩ := held_mem.mp (e.component_ne x hi)
  have he := Real.log_le_log (Nat.cast_pos.mpr (Nat.mul_pos hr (Many.part_pos i)))
    (Nat.cast_le.mpr hk')
  rw [Nat.cast_mul,Real.log_mul (Nat.cast_ne_zero.mpr hr.ne')
    (Nat.cast_ne_zero.mpr (Many.part_pos i).ne')] at he
  exact ⟨d.kept (Many.smooth_part i) hk,by unfold Case.H;linarith⟩

variable (h : e.Fit d x)
include h

lemma Fit.component_prefix (j : ℝ) (r : ℕ) :
    Prefix Many.part (e.component x j r) (d.b.w 12) := by
  have he := h.main.moving (slide_bd c j)
  by_cases hr : r = 0
  · rw [show e.component x j r = (e.main.short x).term (slide c j) by ext1 i;simp [hr,component]]
    exact he
  exact he.cut_mul (Nat.pos_of_ne_zero hr) _

lemma Fit.tag_bound (j : ℝ) (r : ℕ) : ‖e.tag x j r‖ ≤ d.b.w 1000 := by
  rw [tag,norm_mul,e.spin_norm,one_mul]
  exact (h.component_prefix j r).total.trans (d.b.le (by decide))

end Setup
end TriangleRv01.Low
