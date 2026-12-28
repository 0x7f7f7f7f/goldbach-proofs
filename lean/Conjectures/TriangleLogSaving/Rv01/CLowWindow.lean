import Conjectures.TriangleLogSaving.Rv01.CLowSound

noncomputable section
namespace TriangleRv01.Low.Tape
open Finset Real Osc
open scoped Classical
variable {c : Case} (u : Tape c)

def full (x : Small c → ℝ) := sound c u.a x
def short (x : Small c → ℝ) := sound c u.marked x
def tail (x : Small c → ℝ) := sound c u.dropped x

lemma split (x : Small c → ℝ) (s : ℝ) (i : Index c) :
    (u.full x).term s i = (u.short x).term s i + (u.tail x).term s i := by
  by_cases h : c.keep (Many.part i) <;>
    simp [full,short,tail,sound,Many.Sound.term,marked,dropped,h]

lemma short_term (x : Small c → ℝ) (s : ℝ) (i : Index c) :
    (u.short x).term s i = if c.keep (Many.part i) then (u.full x).term s i else 0 := by
  by_cases h : c.keep (Many.part i) <;> simp [full,short,sound,Many.Sound.term,marked,h]

lemma split_val (x : Small c → ℝ) (s : ℝ) :
    (u.full x).val s = (u.short x).val s + (u.tail x).val s := by
  simp only [Many.Sound.val,u.split,sum_add_distrib]

lemma split_first (x : Small c → ℝ) (s : ℝ) :
    (u.full x).first s = (u.short x).first s + (u.tail x).first s := by
  simp only [Many.Sound.first,u.split,add_mul,sum_add_distrib]
  rfl

lemma split_second (x : Small c → ℝ) (s : ℝ) :
    (u.full x).second s = (u.short x).second s + (u.tail x).second s := by
  simp only [Many.Sound.second,u.split,add_mul,sum_add_distrib]
  rfl

namespace Good
variable {d : Room c} {u : Tape c} {x : Small c → ℝ}
    (h : u.Good d x) {s : ℝ}
include h

lemma moving (hs : |s| ≤ 40) : Prefix Many.part ((u.short x).term s) (d.b.w 12) :=
  d.modulate (i:=6) (j:=4) (u:=u.marked) (x:=x) (by decide) (by decide)
    h.1 (d.rate_small u x) hs

lemma short_le (hs : |s| ≤ 40) : Bounded (u.short x) s (d.b.w 21) :=
  d.size (j:=4) (u:=u.marked) (x:=x) (i:=12) (by decide) (by decide)
    (h.moving hs) (d.rate_small u x)

lemma tail_le (hs : |s| ≤ 40) :
    Bounded (u.tail x) s (d.b.w (-8800000000000000000)) := by
  have hl : ∀ i, (sound c u.dropped x).amp i ≠ 0 →
      Real.log (Many.part i) ≤ d.b.w 2315520000000000 := fun i _ => d.rate_large i
  have ht := d.modulate (i:= -9000000000000000000) (j:=2315520000000000)
    (k:= -8900000000000000000) (u:=u.dropped) (x:=x) (by decide) (by decide) h.2 hl hs
  exact d.size (j:=2315520000000000) (by decide) (by decide) ht hl

lemma full_le (hs : |s| ≤ 40) : Bounded (u.full x) s (d.b.w 22) := by
  obtain ⟨hs1,hs2,hs3⟩ := h.short_le hs
  obtain ⟨ht1,ht2,ht3⟩ := h.tail_le hs
  constructor
  · rw [u.split_val]
    exact d.b.lift_add hs1 ht1 le_rfl (by decide)
  · rw [u.split_first]
    exact d.b.lift_add hs2 ht2 le_rfl (by decide)
  · rw [u.split_second]
    exact d.b.lift_add hs3 ht3 le_rfl (by decide)

end Good
end TriangleRv01.Low.Tape
