import Conjectures.LanglandsBridges.HighestRootCommonFibres.Words
import Conjectures.LanglandsBridges.HighestRootCommonFibres.Roots
import Conjectures.LanglandsBridges.HighestRootCommonFibres.CompactOps
import Conjectures.LanglandsBridges.HighestRootCommonFibres.LatticeOps

noncomputable section
open scoped Classical
namespace HRC
open EIC (L Rt Op ip)
open ERL (F O inc)

variable {n : ℕ} {k : Type} [Field k]

namespace Lift

private theorem compact_rows (hn : n = 2 ∨ n = 3) (l : List (E n k))
    (hl : ∀ p ∈ l, p.1 ≠ p.2.1) : word (l.map incRow) ∈ Kgrp k := by
  induction l with
  | nil => exact (Kgrp k).one_mem
  | cons p l ih =>
    rw [List.map_cons, word_cons]
    apply (Kgrp k).mul_mem (ih (fun e he => hl e (List.mem_cons_of_mem _ he)))
    refine x_mem_Kgrp (Aroot_rt hn (hl p (List.mem_cons_self ..))) ?_
    change ERL.Intg (if p.1 < p.2.1 then inc k p.2.2 else -(inc k p.2.2))
    split
    · exact ERL.intg_inc _
    · exact (ERL.intg_inc _).neg

private theorem reflect_theta (hn : n = 2 ∨ n = 3) (i : Fin n) :
    EIC.refl (delta i) theta = beta i := by
  have hi : ip (delta i) theta = 1 := by
    revert i
    rcases hn with rfl | rfl <;> decide +kernel
  rw [EIC.refl, hi, one_smul, beta]

private theorem path_last (q : ℕ) (i : Fin n) (w : G k) (b : List (L × O k)) :
    path q i (w ++ [(b, true)]) =
      scale k theta * word (b.map (fun p => (p.1, inc k p.2))) * path q i w := by
  rw [path, List.foldl_append]
  rfl

private theorem large_last (q : ℕ) (i : Fin n) (h : T n k) (l : List (E n k)) :
    large q i (h ++ [l]) = scale k (beta i) * word (l.map incRow) * large q i h := by
  rw [large, List.foldl_append]
  rfl

/-- The next compact word cancels the preceding correction on its right.
    The new correction on the left is a representative of the reflection
    carrying the highest root to the desired step. -/
private theorem all_prefixes (hn : n = 2 ∨ n = 3) (q : ℕ) (i : Fin n) (h : T n k)
    (hh : ∀ l ∈ h, ∀ p ∈ l, p.1 ≠ p.2.1) :
    ∃ w : G k, good h.length w ∧ ∀ s : ℕ, ∃ c ∈ Kgrp k,
      path q i (w.take s) = c * large q i (h.take s) := by
  induction h using List.reverseRecOn with
  | nil =>
    refine ⟨[], ⟨rfl, by simp⟩, fun s => ⟨1, (Kgrp k).one_mem, ?_⟩⟩
    rw [one_mul, List.take_nil, List.take_nil]
    rfl
  | append_singleton h l ih =>
    obtain ⟨w, hw, hpre⟩ := ih (fun j hj => hh j (List.mem_append_left _ hj))
    obtain ⟨c, hc, he⟩ := hpre h.length
    rw [List.take_of_length_le hw.1.le, List.take_of_length_le le_rfl] at he
    obtain ⟨c', hc', _, hcc⟩ := Kgrp_inv hc
    have hl := compact_rows hn l (hh l (by simp))
    have hr : rep (delta i) (1 : F k) ∈ Kgrp k := rep_mem_Kgrp (delta_rt hn i) ERL.exact_one
    obtain ⟨b, hb, he'⟩ := Kgrp_word ((Kgrp k).mul_mem ((Kgrp k).mul_mem hr hl) hc')
    have hwlen := hw.1
    refine ⟨w ++ [(b, true)], ⟨by simp [hwlen], ?_⟩, ?_⟩
    · intro p hp
      rcases List.mem_append.mp hp with h | h
      · exact hw.2 p h
      · obtain rfl := List.mem_singleton.mp h
        exact hb
    intro s
    by_cases hs : s ≤ h.length
    · rw [List.take_append_of_le_length (show s ≤ w.length by omega),
        List.take_append_of_le_length hs]
      exact hpre s
    have hw' : (w ++ [(b, true)]).length ≤ s := by simp; omega
    have hh' : (h ++ [l]).length ≤ s := by simp; omega
    refine ⟨_, hr, ?_⟩
    rw [List.take_of_length_le hw', List.take_of_length_le hh', path_last, large_last, he', he]
    rw [mul_assoc _ _ (c * _), mul_assoc _ c', ← mul_assoc c', hcc, one_mul,
      ← mul_assoc (scale k theta), ← mul_assoc (scale k theta),
      scale_rep theta (delta_rt hn i) one_ne_zero, reflect_theta hn]
    simp only [mul_assoc]

end Lift

theorem lift_flag (hn : n = 2 ∨ n = 3) (q : ℕ) (i : Fin n) (h : T n k) (hh : flag q h) :
    ∃ w : G k, good q w ∧ ∀ s : ℕ, s ≤ q →
      same (path q i (w.take s)) (large q i (h.take s)) := by
  obtain ⟨w, hw, hpre⟩ := Lift.all_prefixes hn q i h hh.2
  rw [hh.1] at hw
  refine ⟨w, hw, fun s _ => ?_⟩
  obtain ⟨c, hc, he⟩ := hpre s
  rw [he]
  exact same_Kgrp hc _

end HRC
end
