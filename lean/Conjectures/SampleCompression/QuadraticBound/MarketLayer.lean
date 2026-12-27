import Conjectures.SampleCompression.QuadraticBound.ActionTransition
import Conjectures.SampleCompression.QuadraticBound.Terminal

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.ActionMarket.Data

open Finset SampleCompression.Compactness SampleCompression.Separation
open SampleCompression.Contraction SampleCompression.ActivationPrices
open SampleCompression.Score
open scoped Classical

variable {X : Type} [Finite X] {H : Set (X → Bool)} [Fintype ↥H]
    {S : Sample X} {rank : (X → Bool) → ℕ} {inj : Set.InjOn rank H}
    {P : Finset ↥S} {q : Potential.Law ↥H} {n D : ℕ}
    {m : Data inj P q n (D : ℝ) Terminal.ζ} {z : m.Solution}

def keepFlag (m : Data inj P q n (D : ℝ) Terminal.ζ) (z : m.Solution) (a : m.Action) :=
  decide (z.1 a ≠ 1 / 4)

def bottomFlag (m : Data inj P q n (D : ℝ) Terminal.ζ) (z : m.Solution) (a : m.Action) :=
  decide (z.1 a = (D : ℝ) * m.frequency a)

namespace Selected
variable (sel : m.Selected z)
include sel

theorem mass_kept :
    1 / 16 ≤ ∑ a, if m.keepFlag z a then m.weight a else 0 := by
  have h := sel.away_from_top
  rw [sum_filter] at h
  simp only [keepFlag,decide_eq_true_eq]
  exact le_trans (by norm_num : (1:ℝ)/16 ≤ 4095/32768) h

theorem individual (a : m.Action) : m.weight a ≤ z.1 a * q.prob (m.row a) := by
  have hd : 1 ≤ (D : ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr
    (show D ≠ 0 by intro e; have h := m.pos; rw [e,Nat.cast_zero] at h; exact lt_irrefl _ h))
  have h := (le_mul_of_one_le_left (m.spec a).2.1.le hd).trans (sel.rate a).1
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left h (q.nonneg _)

variable {Ω : Type} [Fintype Ω]

theorem layer (law : Score.Law Ω) (mode : Ω → Finset m.Action)
    (F : Finset m.Action → Finset ↥S) (b : Ω → Table S n → Bool)
    (s t : Ω → m.Action → ℝ)
    (margin : ∀ a, avg law (fun w => Hit.bit (Modes.active (mode w) a)) = z.1 a)
    (pair : ∀ a d, m.index a ≠ m.index d → avg law (fun w =>
      Hit.bit (Modes.active (mode w) a) * Hit.bit (Modes.active (mode w) d)) = z.1 a * z.1 d)
    (extras : avg law (fun w => ((F (mode w)).card : ℝ)) ≤ D)
    (hs : ∀ w a, s w a ∈ Set.Icc (0 : ℝ) 1)
    (ht : ∀ w a, t w a ∈ Set.Icc (0 : ℝ) 1)
    (pos : ∀ w a, 0 < law.prob w → Modes.active (mode w) a = true → b w (m.index a) = true)
    (force : ∀ w a, 0 < law.prob w → m.bottomFlag z a = true →
      Modes.active (mode w) a = true → ∃ x ∈ m.changed a, x ∈ F (mode w))
    (good : ∀ a, m.keepFlag z a = true → z.1 a / 8192 ≤ avg law (fun w =>
      Hit.bit (Modes.active (mode w) a) * (Hit.gate (s w a) (t w a) *
        Hit.target (m.bottomFlag z a) (rejection m.uses (z.2 (mode w)) a))))
    (erase : ∀ a, avg law (fun w => s w a *
      (Hit.bit (!b w (m.index a)) * Hit.chance (fun x => z.2 (mode w) (.inl x))
        (F (mode w)) (m.changed a))) = z.1 a * avg law (fun w =>
        Hit.bit (!b w (m.index a)) * Hit.chance (fun x => z.2 (mode w) (.inl x))
        (F (mode w)) (m.changed a))) :
    avg law (fun w => Hit.length (fun x => z.2 (mode w) (.inl x)) (F (mode w))) ≤ 2 * D ∧
    1 / 1048576 ≤ avg law (fun w => avg (Hit.draw (fun x => z.2 (mode w) (.inl x)))
      (fun c => ∑ a, Hit.weight (m.keepFlag z a) (m.weight a) (z.1 a) (s w a) (t w a) *
        bitScore (b w (m.index a)) (Hit.hit (m.changed a) (Hit.table (F (mode w)) c)))) := by
  refine Hit.priced_layer law m.changed m.row m.index (F ∘ mode)
    (z.2 ∘ mode) (fun w a => b w (m.index a)) (fun w => Modes.active (mode w))
    (m.keepFlag z) (m.bottomFlag z) m.weight z.1 s t q.prob (capacity q D)
    m.pos (ζ := Terminal.ζ) (by norm_num [Terminal.ζ]) le_rfl
    (fun a => (m.weight_pos a).le) sel.positive_rate m.total.2 sel.mass_kept m.unique
    (fun a => (m.spec a).1) sel.individual (fun a => m.row_load (m.row a)) m.column_load
    m.capacity_pos (fun _ => rfl) ?_ (fun w => sel.price (mode w))
    margin pair extras hs ht pos force good erase
  intro a
  simp [capacity,(m.spec a).1]

end Selected

end SampleCompression.ActionMarket.Data
end
