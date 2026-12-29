import Conjectures.TriangleLogSaving.Ec03.Concentrate
import Conjectures.TriangleLogSaving.Ec03.Cycle
import Conjectures.TriangleLogSaving.Ec03.Budget

open Finset Real
noncomputable section
namespace EC03

def Many (N : ℕ) : Prop :=
  ∃ n ≥ max N 4, Even n ∧ 4 ∣ n ∧ 1 ≤ log n ∧ ∃ A : Finset Ring4,
    (∀ r ∈ A, ∀ t ∈ A, r ≠ t → ∀ i j, r i ≠ t j) ∧
    (∀ r ∈ A, ok n r) ∧
    (n:ℝ) ≤ (A.card:ℝ)*(1 + log n)^2

theorem Sample.many {U R Y Z d P z N : ℕ} [Fact P.Prime] {D E : Finset (ℕ × ℕ)}
    (h : Sample U R Y Z d P z D E) (hN : N ≤ Y) : Many N := by
  have s := h.par.sc
  obtain ⟨n,T,⟨x,hx⟩,hsub,he,hf⟩ := h.concentrate
  have f := (h.extract x (hsub hx)).1
  have hn := he x hx
  have h4 : 4 ∣ n := hn ▸ f.parity.2.2.2.2.2.2
  have h2 := even_iff_two_dvd.mpr (dvd_trans (by decide : 2 ∣ 4) h4)
  have hlo := f.lower.trans hn.le
  have hhi := hn.ge.trans f.normal.2
  have hy := (self_pow Y 2000 (by decide)).trans hlo
  have hmin : max N 4 ≤ n := (max_le hN ((by decide : 4 ≤ 200).trans s.ybig)).trans hy
  have hlog : 1 ≤ log n :=
    s.hlog.trans (log_le_log (Nat.cast_pos.mpr s.ypos) (Nat.cast_le.mpr hy))
  have hvalid : ∀ t ∈ T, ∃ r, valid n z t.1.val t.2.val r := by
    intro t ht
    obtain ⟨fr,parts⟩ := h.extract t (hsub ht)
    rw [← he t ht]
    exact valid_at h.par fr parts
  obtain ⟨A,hd,hr,hc⟩ := pack T n z f.zone he hvalid
  refine ⟨n,hmin,h2,h4,hlog,A,hd,hr,?_⟩
  rw [hc]
  exact budget h.par hlo hhi hf h.size

end EC03
