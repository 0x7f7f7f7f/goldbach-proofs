import Conjectures.LanglandsBridges.HighestRootCommonFibres.Face
import Conjectures.LanglandsBridges.HighestRootCommonFibres.Words

noncomputable section
open scoped Classical
namespace HRC
open EIC (I L Op weyl ht ip Rt)
open ERL (F inc)
variable {n : ℕ} {k : Type} [Field k] {l : List I}

def oriented (i : Fin n) (l : List I) : Prop :=
  ∀ b, Rt b → ht (weyl l b) < 0 → ip (lam i) b ≤ 0

def retracts (k : Type) [Field k] : Prop :=
  ∀ (l : List I) {g : Op (F k)}, g ∈ Kgrp k →
    ∃ c ∈ Kgrp k, ∃ ρ, (Rt ρ ∨ ρ = 0) ∧ ∃ u ∈ up k l,
      scale k theta * g = c * scale k ρ * u ∧
      ∀ {n : ℕ}, (n = 2 ∨ n = 3) → ∀ (i : Fin n), oriented i l →
        ip (lam i) ρ = (n : ℤ) + 1 →
        ∃ c' ∈ Kgrp k, ∃ u' ∈ Agroup n k,
          u' ∈ up k l ∧ scale k theta * g = c' * scale k ρ * u'

theorem small_word {g : Op (F k)} (hg : g ∈ Agroup n k) :
    ∃ v : List (E n k), (∀ p ∈ v, p.1 ≠ p.2.1) ∧ word (v.map incRow) = g := by
  induction hg using Submonoid.closure_induction with
  | one => exact ⟨[], by simp, rfl⟩
  | mem g hg =>
    obtain ⟨a,b,hab,z,⟨t,rfl⟩,rfl⟩ := hg
    refine ⟨[(a,b,if a < b then t else -t)], ?_, ?_⟩
    · intro p hp
      obtain rfl := List.mem_singleton.mp hp
      exact hab
    · rw [List.map_singleton, word_singleton]
      by_cases h : a < b <;> simp [incRow,h]
  | mul g h _ _ ig ih =>
    obtain ⟨v,hv,ev⟩ := ig
    obtain ⟨w,hw,ew⟩ := ih
    refine ⟨w ++ v, ?_, by rw [List.map_append, word_append, ev, ew]⟩
    intro p hp
    exact (List.mem_append.mp hp).elim (hw p) (hv p)

-- The zero step is allowed here. It will be excluded by the equality case.
theorem step_form (hret : retracts k) (hn : n = 2 ∨ n = 3) (i : Fin n) (l : List I)
    (b : Bool) {g : Op (F k)} (hg : g ∈ Kgrp k) :
    ∃ a : L, ip (lam i) a ≤ (n : ℤ) + 1 ∧ ∃ c ∈ Kgrp k, ∃ u ∈ up k l,
      scale k (if b then theta else 0) * g = c * (scale k a * u) ∧
      (oriented i l → ip (lam i) a = (n : ℤ) + 1 →
        b = true ∧ (∃ j, a = gamma i j) ∧ u ∈ Agroup n k) := by
  cases b
  · refine ⟨0, by rw [EIC.ip_zero_right]; omega, g, hg, 1, (up k l).one_mem,
        by simp [scale_zero], ?_⟩
    intro _ he
    rw [EIC.ip_zero_right] at he
    omega
  obtain ⟨c,hc,a,ha,u,hu,he,h⟩ := hret l hg
  refine ⟨a, lam_le hn i ha, ?_⟩
  by_cases good : oriented i l ∧ ip (lam i) a = (n : ℤ) + 1
  · obtain ⟨c',hc',u',hu',hp,he'⟩ := h hn i good.1 good.2
    exact ⟨c',hc',u',hp,by rw [← mul_assoc]; exact he',
      fun _ _ => ⟨rfl, (lam_eq_iff hn i ha).mp good.2, hu'⟩⟩
  · exact ⟨c,hc,u,hu,by rw [← mul_assoc]; exact he, fun hor hq => (good ⟨hor,hq⟩).elim⟩

end HRC
