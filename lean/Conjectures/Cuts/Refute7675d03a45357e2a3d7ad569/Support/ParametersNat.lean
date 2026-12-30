import Conjectures.Cuts.Refute7675d03a45357e2a3d7ad569.Support.ParametersLog

namespace GS03Support.Parameters

lemma length_bounds {m q r M d L : ℕ} (hm : 100 ≤ m)
    (hq : q = 6000*m) (hr : q = 6*r) (hM : M = 3*2^(160*m)+2)
    (hd : d = M*(2*r)) (hL : L = 3*d+3*r) :
    50 ≤ M ∧ 100*r ≤ d ∧ 2^(160*m) ≤ d ∧ d ≤ 2^(180*m) ∧
      L+1 ≤ 4*d ∧ q ≤ L ∧ L+1 ≤ 2^(200*m) := by
  have hx : (2:ℕ)^6 ≤ 2^(160*m) := Nat.pow_le_pow_right (by decide) (by omega)
  have hM' : 50 ≤ M := by omega
  have hd' : 100*r ≤ d := by
    have := Nat.mul_le_mul_right (2*r) hM'
    rw [hd]
    refine le_trans ?_ this
    omega
  have hMle : M ≤ d := by
    rw [hd]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have hMu : M ≤ 2^(161*m) := by
    refine le_trans (b := 5*2^(160*m)) (by omega) ?_
    exact power_product (by decide : 5 ≤ (2:ℕ)^3) (le_refl _) (by omega)
  have hdu : d ≤ 2^(180*m) := by
    rw [hd]
    exact power_product hMu (le_trans (by omega : 2*r ≤ q) (q_bound hm hq)) (by omega)
  have hLu : L+1 ≤ 4*d := by omega
  refine ⟨hM', hd', by omega, hdu, hLu, by omega, hLu.trans ?_⟩
  exact power_product (by decide : 4 ≤ (2:ℕ)^2) hdu (by omega)

/-- The remainder after taking pairs of blocks fits in the gap budget. -/
lemma layout {m N L d : ℕ} (hm : 100 ≤ m)
    (hn : 2^(6000*m) ≤ N) (hL : 0 < L)
    (hl : L+1 ≤ 2^(200*m)) (hdr : L+1 ≤ 4*d) :
    ∃ H : ℕ, 1 ≤ H ∧ 2*H*L ≤ N ∧ N+2 ≤ 2*H*L + 2*H ∧ N ≤ 8*H*d := by
  have hl' : L ≤ 2^(200*m) := by omega
  have hb : 2*L ≤ 2^(1+200*m) :=
    power_product (by decide : 2 ≤ (2:ℕ)^1) hl' (le_refl _)
  have hgap : (L+1)*(2*L) ≤ N := le_trans (power_product hl hb (by omega)) hn
  let H := N/(2*L)
  have hp : 0 < 2*L := by positivity
  have hlh : L+1 ≤ H := (Nat.le_div_iff_mul_le hp).mpr hgap
  have hlo : H*(2*L) ≤ N := (Nat.le_div_iff_mul_le hp).mp (le_refl _)
  have hhi : N < (H+1)*(2*L) := by
    by_contra! h
    have h' : H+1 ≤ H := (Nat.le_div_iff_mul_le hp).mpr h
    omega
  have hk : N+2 ≤ 2*H*L + 2*H := by nlinarith only [hhi, hlh]
  refine ⟨H, by omega, ?_, hk, ?_⟩
  · exact le_trans (le_of_eq (by ring)) hlo
  · nlinarith only [hk, Nat.mul_le_mul_left (2*H) hdr]

end GS03Support.Parameters
