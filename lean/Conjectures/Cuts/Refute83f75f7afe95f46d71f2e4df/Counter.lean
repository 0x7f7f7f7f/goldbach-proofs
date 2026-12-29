import Conjectures.Cuts.Refute83f75f7afe95f46d71f2e4df.Cycle
import Conjectures.Cuts.Refute83f75f7afe95f46d71f2e4df.TransferPigeon

open Finset Filter Real
noncomputable section
namespace EG02


def rate (Z : ℕ) : ℝ := threshold / (2*75^2*(Z:ℝ)^3)

theorem rate_pos {Z : ℕ} (hZ : 4 ≤ Z) : 0 < rate Z := by
  have : 0 < Z := by omega
  have := threshold_pos
  unfold rate
  positivity

def counter (c : ℝ) (N : ℕ) : Prop :=
  ∃ n : ℕ, N ≤ n ∧ Even n ∧ 4 ∣ n ∧ ∃ R : Finset Ring4,
    (∀ r ∈ R, ∀ t ∈ R, r ≠ t → ∀ i j, r i ≠ t j) ∧
    (∀ r ∈ R, ok n r ∧ det r = 0) ∧
    c*n/(1 + log n)^2 < (R.card:ℝ)

private theorem weak_pow {N Y m : ℕ} (h : N ≤ Y) (hm : m ≠ 0) :
    N ≤ Y^m := h.trans (Nat.le_self_pow hm Y)

theorem Sample.counterexample {Y Z d P z N : ℕ} [Fact P.Prime] {D : Finset ℕ}
    (h : Sample Y Z d P z D) (hN : N ≤ Y) : counter (rate Z) N := by
  let S := pool (P := P) Y Z z D
  let f : ZMod P × ZMod P → ℕ := fun x => center z x.1.val x.2.val
  have s := h.scale
  have hf : ∀ x ∈ S, 1 ≤ f x ∧ f x ≤ 75*Z*Y^2000 ∧ log Y ≤ 1 + log (f x) := by
    intro x hx
    have g := (h.extract x hx).1
    exact ⟨(s.ypow _).trans_le g.lower,g.normal.2,
      (log_bounds s _ g.lower g.normal.2).1⟩
  obtain ⟨n,⟨x,hx⟩,hn⟩ := pick_many S f (Y^2000) Z (log Y) threshold
    (s.ypow _) s.zone (zero_lt_one.trans_le s.hlog) threshold_pos hf h.size
  have hfx := mem_filter.mp hx
  have g := (h.extract x hfx.1).1
  have hne : center z x.1.val x.2.val = n := hfx.2
  have h4 : 4 ∣ n := hne ▸ g.parity.2.2.2.2.2.2
  have hN' : N ≤ n := (weak_pow hN (by decide : 2000 ≠ 0)).trans (g.lower.trans hne.le)
  have h2 := even_iff_two_dvd.mpr (dvd_trans (by decide : 2 ∣ 4) h4)
  let T := S.filter fun t => f t = n
  have hvalid : ∀ t ∈ T, ∃ r, valid n z t.1.val t.2.val r := by
    intro t ht
    obtain ⟨ht,he⟩ := mem_filter.mp ht
    obtain ⟨a,b⟩ := h.extract t ht
    rw [← he]
    exact valid_at s h.divs a b
  obtain ⟨R,he,hv,hc⟩ := pack T n z g.zone (fun _ ht => (mem_filter.mp ht).2) hvalid
  exact ⟨n,hN',h2,h4,R,he,hv,by rw [hc]; exact hn⟩

/-- The constant is uniform: choose the slope scale before the size threshold. -/
theorem unbounded : ∃ c : ℝ, 0 < c ∧ ∀ N, counter c N := by
  obtain ⟨Z,hZ,h⟩ := enough
  refine ⟨rate Z,rate_pos hZ,?_⟩
  intro N
  obtain ⟨Y,hY,hN⟩ := (h.and (eventually_ge_atTop N)).exists
  obtain ⟨P,hp,d,z,D,a⟩ := hY
  have : Fact P.Prime := ⟨hp⟩
  exact a.counterexample hN

end EG02
