import Conjectures.TriangleLogSaving.Er04.EventMass
import Conjectures.TriangleLogSaving.Er04.LeftCount
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace ER4
open Finset Filter

/-- The exponent is chosen before n and before the edge family. -/
theorem side_bound (B ε : ℝ) (hB : 1 ≤ B) (hε : 0 < ε) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∃ N : ℕ, 4 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      sigma n (cut n) ≤ B → ∀ F : Finset Edge, (∀ e ∈ F, Fit n e) →
        (∀ e ∈ F, ¬ Stable n α e.1.1) → (F.card : ℝ) ≤ ε * n / (1 + Real.log n)^2 := by
  let C := 1600 * 6000000 * B^2 * 109
  have hb : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have hC : 0 < C := by unfold C; positivity
  have hd : 0 < ε / C := by positivity
  obtain ⟨α,hα,hα',hev⟩ := events_small _ hd
  have hlog : Tendsto (fun n : ℕ => Real.log (cut n)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp cut_tendsto)
  have hall : ∀ᶠ n : ℕ in atTop, sigma n (cut n) ≤ B →
      ∀ F : Finset Edge, (∀ e ∈ F, Fit n e) →
        (∀ e ∈ F, ¬ Stable n α e.1.1) → (F.card : ℝ) ≤ ε * n / (1 + Real.log n)^2 := by
    filter_upwards [eventually_ge_atTop 4, cut_tendsto.eventually (eventually_ge_atTop 2),
      hlog.eventually (eventually_ge_atTop 1),cut_tendsto.eventually hev] with n hn ht hl hw
    intro hs F hF hu
    have hln := Real.log_nonneg (show (1 : ℝ) ≤ n by exact_mod_cast (show 1 ≤ n by omega))
    have hL : 0 < 1 + Real.log n := by positivity
    have ht' : 0 < (cut n : ℝ) := by exact_mod_cast (show 0 < cut n by omega)
    have hprod := mul_le_mul hw (tags_weight ht' hl)
      (sum_nonneg fun x _ => by unfold wt; positivity) hd.le
    have hcount := (count_left n B α ht hB hs hα' F hF hu).trans
      (mul_le_mul_of_nonneg_left hprod (by positivity))
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ ≤ (F.card : ℝ) * (40 * Real.log (cut n))^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL.le (log_comparison n hn ht hl) 2)
          (Nat.cast_nonneg _)
      _ = 1600 * ((F.card : ℝ) * (Real.log (cut n))^2) := by ring
      _ ≤ 1600 * (6000000 * B^2 * (n : ℝ) * (ε / C * 109)) :=
        mul_le_mul_of_nonneg_left hcount (by norm_num)
      _ = ε / C * C * n := by unfold C; ring
      _ = ε * n := by rw [div_mul_cancel₀ _ hC.ne']
  obtain ⟨N,hN⟩ := eventually_atTop.mp hall
  exact ⟨α,hα,hα',max 4 N,le_max_left _ _,fun n hn => hN n ((le_max_right _ _).trans hn)⟩

def flipEdge (e : Edge) : Edge := ((e.1.2,e.1.1),(e.2.2,e.2.1))

theorem fit_flip {n : ℕ} {e : Edge} (h : Fit n e) : Fit n (flipEdge e) := by
  refine ⟨h.b,h.a,(Nat.add_comm _ _).trans h.sum,h.q,h.p,h.hq,h.hp,h.right,h.left,?_⟩
  simp only [flipEdge]
  rw [Nat.mul_comm]
  exact h.cop

theorem unstable_bound (B ε : ℝ) (hB : 1 ≤ B) (hε : 0 < ε) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∃ N : ℕ, 4 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      sigma n (cut n) ≤ B → ∀ F : Finset Edge, (∀ e ∈ F, Fit n e) →
        (∀ e ∈ F, ¬ (Stable n α e.1.1 ∧ Stable n α e.1.2)) →
        (F.card : ℝ) ≤ ε * n / (1 + Real.log n)^2 := by
  classical
  obtain ⟨α,hα,hα',N,hN,h⟩ := side_bound B (ε / 2) hB (by positivity)
  refine ⟨α,hα,hα',N,hN,?_⟩
  intro n hn hs F hF hu
  let L := F.filter fun e => ¬ Stable n α e.1.1
  let R := F.filter fun e => ¬ Stable n α e.1.2
  have hl := h n hn hs L (fun e he => hF e (mem_filter.mp he).1) (fun _ he => (mem_filter.mp he).2)
  have hr : (R.card : ℝ) ≤ ε / 2 * n / (1 + Real.log n)^2 := by
    have hi : Set.InjOn flipEdge (↑R : Set Edge) :=
      fun _ _ _ _ heq => congrArg flipEdge heq
    rw [← card_image_of_injOn hi]
    apply h n hn hs
    · intro e he
      obtain ⟨f,hf,rfl⟩ := mem_image.mp he
      exact fit_flip (hF f (mem_filter.mp hf).1)
    · intro e he
      obtain ⟨f,hf,rfl⟩ := mem_image.mp he
      exact (mem_filter.mp hf).2
  have hsub : F ⊆ L ∪ R := by
    intro e he
    by_cases ha : Stable n α e.1.1
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨he,fun hb => hu e he ⟨ha,hb⟩⟩))
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨he,ha⟩))
  have hc := (card_le_card hsub).trans (card_union_le L R)
  calc
    _ ≤ (L.card : ℝ) + R.card := by exact_mod_cast hc
    _ ≤ ε / 2 * n / (1 + Real.log n)^2 + ε / 2 * n / (1 + Real.log n)^2 := add_le_add hl hr
    _ = _ := by ring

end ER4
