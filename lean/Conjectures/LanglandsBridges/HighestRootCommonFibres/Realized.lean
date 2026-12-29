import Conjectures.LanglandsBridges.HighestRootCommonFibres.StepForm
import Conjectures.LanglandsBridges.HighestRootCommonFibres.LatticeOps

noncomputable section
open scoped Classical
namespace HRC
open EIC (L Op Rt)
open ERL (O F)

variable {k : Type} [Field k] {n q : ℕ} {i : Fin n} {w : G k}

-- The factor on the left of the triangular representative belongs to the
-- small group. Its inverse can therefore be included in the next row word.
def realized (q : ℕ) (i : Fin n) (w : G k) (z : Op (F k)) : Prop :=
  (∀ p ∈ w, p.2 = true) ∧
  ∃ h : T n k, flag w.length h ∧
    (∀ s : ℕ, s ≤ w.length → same (path q i (w.take s)) (large q i (h.take s))) ∧
    ∃ b ∈ Agroup n k, large q i h = b * z

theorem realized_nil (k : Type) [Field k] (q : ℕ) (i : Fin n) :
    realized q i ([] : G k) (scale k (q • delta i) * 1) := by
  refine ⟨by simp, [], ⟨rfl, by simp⟩, ?_, 1, (Agroup n k).one_mem, ?_⟩
  · intro s _
    rw [List.take_nil,List.take_nil]
    exact fun _ => Iff.rfl
  · rw [one_mul,mul_one]
    rfl

theorem realized_next (hn : n = 2 ∨ n = 3) {z u c : Op (F k)}
    {p : List (L × O k) × Bool} {a : L} (hz : realized q i w z) (hc : c ∈ Kgrp k)
    (hp : p.2 = true) (ha : ∃ j, a = gamma i j) (hu : u ∈ Agroup n k)
    (he : path q i (w ++ [p]) = c * (scale k a * (u * z))) :
    realized q i (w ++ [p]) (scale k a * (u * z)) := by
  obtain ⟨hw,h,hh,hpre,b,hb,hl⟩ := hz
  obtain ⟨j,rfl⟩ := ha
  obtain ⟨r,hr,hr'⟩ := small_reflection k hn i j
  obtain ⟨b',hb',hbb⟩ := small_inverse hn hb
  obtain ⟨v,hv,hv'⟩ :=
    small_word ((Agroup n k).mul_mem ((Agroup n k).mul_mem hr hu) hb')
  have hx : large q i (h ++ [v]) = r * (scale k (gamma i j) * (u * z)) := by
    simp only [large, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change scale k (beta i) * word (v.map incRow) * large q i h =
      r * (scale k (gamma i j) * (u * z))
    simp only [hv',hl,mul_assoc]
    rw [← mul_assoc b', hbb, one_mul, ← mul_assoc, hr', mul_assoc]
  have hf : flag (w ++ [p]).length (h ++ [v]) := by
    refine ⟨by simp only [List.length_append, List.length_singleton, hh.1], ?_⟩
    intro v' hm
    rcases List.mem_append.mp hm with hm|hm
    · exact hh.2 _ hm
    · obtain rfl := List.mem_singleton.mp hm
      exact hv
  refine ⟨?_, h ++ [v], hf, ?_, r, hr, hx⟩
  · intro x hm
    rcases List.mem_append.mp hm with hm|hm
    · exact hw x hm
    · rwa [List.mem_singleton.mp hm]
  intro s hs
  rcases le_or_gt s w.length with hs'|hs'
  · rw [List.take_append_of_le_length hs', List.take_append_of_le_length
      (show s ≤ h.length by rw [hh.1]; exact hs')]
    exact hpre s hs'
  · have hs'' : s = (w ++ [p]).length := by
      simp only [List.length_append, List.length_singleton] at hs ⊢
      omega
    rw [hs'', List.take_length, ← hf.1, List.take_length, he, hx]
    exact (same_Kgrp hc _).trans (same_Kgrp (small_le_Kgrp hn hr) _).symm

end HRC
