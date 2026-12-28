import Conjectures.TriangleLogSaving.Rv01.CLowMove

noncomputable section
namespace TriangleRv01.Low
open Finset Real Osc
open scoped Classical
variable {c : Case}

def sound (c : Case) (a : Index c → ℂ) (x : Small c → ℝ) : Many.Sound (Index c) where
  amp i := a i * wave (powers i) x
  rate i := Real.log (Many.part i)
  nn i := Many.part_log i

structure Bounded {D : Type} [Fintype D] (A : Many.Sound D) (s M : ℝ) : Prop where
  val : ‖A.val s‖ ≤ M
  first : ‖A.first s‖ ≤ M
  second : ‖A.second s‖ ≤ M

namespace Room
variable (d : Room c)
include d
lemma twice_Z : 2*c.Z ≤ d.b.w 4 :=
  d.b.mul_le d.b.w2 d.zhi (zero_le_one.trans d.zlo) le_rfl

lemma rate_small (u : Tape c) (x : Small c → ℝ) (i : Index c)
    (hi : (sound c u.marked x).amp i ≠ 0) : Real.log (Many.part i) ≤ d.b.w 4 := by
  refine (d.kept (Many.smooth_part _) ?_).trans d.twice_Z
  by_contra hh
  exact hi (by simp [sound,Tape.marked,hh])

lemma rate_large (i : Index c) : Real.log (Many.part i) ≤ d.b.w 2315520000000000 := by
  refine (d.whole i).trans_eq ?_
  rw [d.scale,d.b.pow]
  rfl

lemma modulate {i j k : ℤ} (hj : 0 ≤ j) (hk : i + j + 2 ≤ k)
    {u : Index c → ℂ} {x : Small c → ℝ} {s : ℝ}
    (h : Prefix Many.part (sound c u x).amp (d.b.w i))
    (hl : ∀ a, (sound c u x).amp a ≠ 0 → Real.log (Many.part a) ≤ d.b.w j)
    (hs : |s| ≤ 40) : Prefix Many.part ((sound c u x).term s) (d.b.w k) := by
  refine (h.moved (d.b.nn _) hl hs).larger ?_
  refine d.b.mul_le le_rfl (j:=j+2) ?_ (by have := d.b.nn j; positivity) (by omega)
  exact d.b.add_le d.b.w0.ge (d.b.mul_le (d.rich.num (by norm_num)) le_rfl
    (d.b.nn _) (k:=1+j) le_rfl) (by omega) (by omega)

lemma size {i j k : ℤ} (hj : 0 ≤ j) (hk : i + 2*j + 1 ≤ k)
    {u : Index c → ℂ} {x : Small c → ℝ} {s : ℝ}
    (h : Prefix Many.part ((sound c u x).term s) (d.b.w i))
    (hl : ∀ a, (sound c u x).amp a ≠ 0 → Real.log (Many.part a) ≤ d.b.w j) :
    Bounded (sound c u x) s (d.b.w k) := by
  have hl' : ∀ a, (sound c u x).term s a ≠ 0 → Real.log (Many.part a) ≤ d.b.w j := by
    intro a ha
    apply hl
    intro he
    exact ha (by rw [Many.Sound.term,he,zero_mul])
  obtain ⟨ha,hb,hc⟩ := h.moments (d.b.ge hj) hl'
  have he : d.b.w i * (3 * d.b.w j ^ 2) ≤ d.b.w k := by
    rw [d.b.pow]
    refine d.b.mul_le le_rfl (j:=1+j*2) ?_ (mul_nonneg (by norm_num) (d.b.nn _)) (by omega)
    exact d.b.mul_le (d.rich.num (by norm_num)) le_rfl (d.b.nn _) (by omega)
  exact ⟨ha.trans he,hb.trans he,hc.trans he⟩

end Room
end TriangleRv01.Low
