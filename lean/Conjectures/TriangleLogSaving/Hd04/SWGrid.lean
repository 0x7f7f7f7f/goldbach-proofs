import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Linarith

namespace HD04.SW

def Stable (b d t : ℕ) : Prop :=
  ∀ j : ℕ, 20*(j*t) ≤ (b+1)*d → 20*(j*t) ≤ b*d

private theorem unique_crossing {b d t i k : ℕ} (ht : d < 2*t)
    (hk : k ≤ 4) (hik : i < k)
    (hi' : ¬ Stable (b+i) d t) (hk' : ¬ Stable (b+k) d t) : False := by
  simp only [Stable, not_forall, not_le] at hi' hk'
  obtain ⟨j,ju,jl⟩ := hi'
  obtain ⟨l,lu,ll⟩ := hk'
  have h1 := Nat.mul_le_mul_right d (show b+i+1 ≤ b+k by omega)
  have h2 := Nat.mul_le_mul_right d (show b+k+1 ≤ b+i+5 by omega)
  have h3 : j < l := by
    by_contra! ge
    have h4 := Nat.mul_le_mul_right t ge
    omega
  have h4 := Nat.mul_le_mul_right t (show j+1 ≤ l by omega)
  rw [Nat.add_mul, Nat.one_mul] at h4
  rw [Nat.add_mul (b+i) 5 d] at h2
  omega

private theorem cover (b d t : ℕ) (ht : d < 2*t) :
    ∃ a : ℕ, ∀ i : ℕ, i ≤ 4 → i ≠ a → Stable (b+i) d t := by
  by_cases he : ∃ i : ℕ, i ≤ 4 ∧ ¬ Stable (b+i) d t
  · obtain ⟨a,ha,h⟩ := he
    refine ⟨a,fun i hi hia => ?_⟩
    by_contra h'
    rcases lt_or_gt_of_ne hia with hi'|hi'
    · exact unique_crossing ht ha hi' h' h
    · exact unique_crossing ht hi hi' h h'
  · exact ⟨5,fun i hi _ => by_contra fun h => he ⟨i,hi,h⟩⟩

private theorem escape (a b c d : ℕ) :
    ∃ i : ℕ, i ≤ 4 ∧ i ≠ a ∧ i ≠ b ∧ i ≠ c ∧ i ≠ d := by
  by_contra! h
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  have h4 := h 4 (by decide)
  omega

theorem grid {R d t t' s s' : ℕ} (hR : 5 ≤ R)
    (ht : d < 2*t) (htt : t < t') (hs : d < 2*s) (hss : s < s') :
    ∃ b : ℕ, 24*R ≤ b ∧ b+1 ≤ 25*R ∧
      Stable b d t ∧ Stable b d t' ∧ Stable b d s ∧ Stable b d s' := by
  obtain ⟨a,ha⟩ := cover (24*R) d t ht
  obtain ⟨a',ha'⟩ := cover (24*R) d t' (by omega)
  obtain ⟨c,hc⟩ := cover (24*R) d s hs
  obtain ⟨c',hc'⟩ := cover (24*R) d s' (by omega)
  obtain ⟨i,hi,ia,ia',ic,ic'⟩ := escape a a' c c'
  exact ⟨24*R+i,by omega,by omega,ha i hi ia,ha' i hi ia',hc i hi ic,hc' i hi ic'⟩

end HD04.SW
