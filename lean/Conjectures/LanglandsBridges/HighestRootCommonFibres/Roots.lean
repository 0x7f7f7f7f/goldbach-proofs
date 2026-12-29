import Conjectures.LanglandsBridges.HighestRootCommonFibres.Data

/- We use the lattice and bilinear identities of E8IntegralCartanObstruction
   by blhqqqqq (Goldbach Proofs, Apache-2.0). -/
noncomputable section
open scoped Classical
namespace HRC
open EIC (L Rt ip ip_sub_left ip_sub_right ip_neg_right ip_zero_right
  ip_zero_left ip_self ip_bound ip_add_left rt_ne_zero rt_sub_iff)

variable {n : ℕ}

theorem theta_rt : Rt theta := by decide +kernel
theorem alpha_rt : Rt alpha := EIC.rt_e 7

theorem xi_zero [NeZero n] (_hn : n = 2 ∨ n = 3) : xi (0 : Fin n) = theta := by
  simp [xi]

theorem delta_rt (hn : n = 2 ∨ n = 3) (i : Fin n) : Rt (delta i) := by
  revert i
  rcases hn with rfl|rfl <;> decide +kernel

theorem beta_rt (hn : n = 2 ∨ n = 3) (i : Fin n) : Rt (beta i) := by
  revert i
  rcases hn with rfl|rfl <;> decide +kernel

theorem gamma_rt (hn : n = 2 ∨ n = 3) (i j : Fin n) : Rt (gamma i j) := by
  revert i j
  rcases hn with rfl|rfl <;> decide +kernel

theorem Aroot_rt (hn : n = 2 ∨ n = 3) {a b : Fin n} (hab : a ≠ b) :
    Rt (Aroot a b) := by
  revert a b
  rcases hn with rfl|rfl <;> decide +kernel

theorem beta_xi (hn : n = 2 ∨ n = 3) (i j : Fin n) :
    ip (beta i) (xi j) = if j.val = 0 then 1 else 0 := by
  revert i j
  rcases hn with rfl|rfl <;> decide +kernel

theorem gamma_sub (_hn : n = 2 ∨ n = 3) (i a b : Fin n) :
    gamma i a - gamma i b = Aroot a b := by
  simp only [gamma, Aroot, sub_sub_sub_cancel_right]

theorem gamma_ip (hn : n = 2 ∨ n = 3) (i j l : Fin n) :
    ip (gamma i j) (gamma i l) = if j = l then 2 else 1 := by
  by_cases h : j = l
  · rw [ite_eq_left h, h, ip_self (gamma_rt hn i l)]
  rw [ite_eq_right h]
  exact (rt_sub_iff (gamma_rt hn i j) (gamma_rt hn i l)).mp
    ((gamma_sub hn i j l).symm ▸ Aroot_rt hn h)

theorem gamma_Aroot (hn : n = 2 ∨ n = 3) (i j a b : Fin n) :
    ip (gamma i j) (Aroot a b) =
      (if j = a then 1 else 0) - (if j = b then 1 else 0) := by
  rw [← gamma_sub hn i a b, ip_sub_right, gamma_ip hn, gamma_ip hn]
  split_ifs <;> decide

theorem delta_diff_orth (hn : n = 2 ∨ n = 3) (i j a b : Fin n) :
    ip (delta i - delta j) (Aroot a b) = 0 := by
  have he : delta i - delta j = gamma j a - gamma i a := by
    unfold gamma
    abel
  rw [he, ip_sub_left, gamma_Aroot hn, gamma_Aroot hn, sub_self]

private theorem sum_delta_xi (hn : n = 2 ∨ n = 3) :
    (∑ i : Fin n, delta i) = ∑ i : Fin n, xi i := by
  rcases hn with rfl|rfl <;> decide +kernel

theorem lam_as_sum (hn : n = 2 ∨ n = 3) (i : Fin n) :
    lam i = ∑ j : Fin n, gamma i j := by
  rw [lam, sum_delta_xi hn]
  simp [gamma, Finset.sum_sub_distrib]

theorem lam_sum (_hn : n = 2 ∨ n = 3) : ∑ i : Fin n, lam i = 0 := by
  simp [lam, Finset.sum_sub_distrib, Finset.mul_sum]

private theorem ip_sum (f : Fin n → L) (v : L) :
    ip (∑ j, f j) v = ∑ j, ip (f j) v := by
  let g : L →+ ℤ := AddMonoidHom.mk' (fun a => ip a v) (fun a b => ip_add_left a b v)
  exact map_sum g _ _

theorem lam_delta (hn : n = 2 ∨ n = 3) (i : Fin n) :
    ip (lam i) (delta i) = -((n : ℤ) + 1) := by
  revert i
  rcases hn with rfl|rfl <;> decide +kernel

theorem lam_gamma (hn : n = 2 ∨ n = 3) (i j : Fin n) :
    ip (lam i) (gamma i j) = (n : ℤ) + 1 := by
  rw [lam_as_sum hn, ip_sum]
  have he (l : Fin n) : ip (gamma i l) (gamma i j) = 1 + if l = j then 1 else 0 := by
    rw [gamma_ip hn]
    split <;> decide
  simp [he, Finset.sum_add_distrib]

theorem lam_orth (hn : n = 2 ∨ n = 3) (i a b : Fin n) :
    ip (lam i) (Aroot a b) = 0 := by
  rw [← gamma_sub hn i a b, ip_sub_right, lam_gamma hn, lam_gamma hn, sub_self]

/-- Distinct roots pair by at most one. The sum exposing the face has
    exactly n summands, so the maximum n+1 requires one of them. -/
private theorem lam_off_face (hn : n = 2 ∨ n = 3) (i : Fin n) {b : L}
    (hb : Rt b ∨ b = 0) (hne : ∀ j, b ≠ gamma i j) :
    ip (lam i) b ≤ (n : ℤ) := by
  rw [lam_as_sum hn, ip_sum]
  have ht (j : Fin n) : ip (gamma i j) b ≤ 1 := by
    rcases hb with hb|rfl
    · by_cases he : b = -gamma i j
      · rw [he, ip_neg_right, ip_self (gamma_rt hn i j)]
        decide
      exact (ip_bound (gamma_rt hn i j) hb (hne j) he).2
    · rw [ip_zero_right]
      decide
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => ht j)

theorem lam_le (hn : n = 2 ∨ n = 3) (i : Fin n) {b : L} (hb : Rt b ∨ b = 0) :
    ip (lam i) b ≤ (n : ℤ) + 1 := by
  by_cases h : ∃ j, b = gamma i j
  · obtain ⟨j, rfl⟩ := h
    exact (lam_gamma hn i j).le
  push Not at h
  exact (lam_off_face hn i hb h).trans (by omega)

theorem lam_eq_iff (hn : n = 2 ∨ n = 3) (i : Fin n) {b : L} (hb : Rt b ∨ b = 0) :
    ip (lam i) b = (n : ℤ) + 1 ↔ ∃ j, b = gamma i j := by
  constructor
  · intro he
    by_contra! h
    have := lam_off_face hn i hb h
    omega
  · rintro ⟨j, rfl⟩
    exact lam_gamma hn i j

theorem lam_balance (hn : n = 2 ∨ n = 3) (v : L)
    (hle : ∀ i : Fin n, ip (lam i) v ≤ 0) (i : Fin n) : ip (lam i) v = 0 := by
  have he : ∑ j : Fin n, ip (lam j) v = 0 := by
    rw [← ip_sum, lam_sum hn, ip_zero_left]
  exact (Finset.sum_eq_zero_iff_of_nonpos (fun j _ => hle j)).mp he i (Finset.mem_univ i)

theorem lam_extreme (hn : n = 2 ∨ n = 3) (i j : Fin n) {b : L} (hb : Rt b)
    (hle : ip (lam i) b ≤ 0) (hp : 0 < ip (gamma i j) b) :
    ∃ l, j ≠ l ∧ b = Aroot j l := by
  have hn' : b ≠ gamma i j := by
    intro he
    rw [he, lam_gamma hn] at hle
    omega
  have hneg : b ≠ -gamma i j := by
    intro he
    rw [he, ip_neg_right, ip_self (gamma_rt hn i j)] at hp
    omega
  have h := (ip_bound (gamma_rt hn i j) hb hn' hneg).2
  have hs : Rt (gamma i j - b) :=
    (rt_sub_iff (gamma_rt hn i j) hb).mpr (by omega)
  have hm := lam_le hn i (Or.inl hs)
  have he : ip (lam i) (gamma i j - b) = (n : ℤ) + 1 := by
    rw [ip_sub_right, lam_gamma hn] at hm ⊢
    omega
  obtain ⟨l, hl⟩ := (lam_eq_iff hn i (Or.inl hs)).mp he
  have hbl : b = gamma i j - gamma i l := by rw [← hl, sub_sub_cancel]
  refine ⟨l, ?_, hbl.trans (gamma_sub hn i j l)⟩
  intro h'
  rw [h', sub_self] at hbl
  exact rt_ne_zero hb hbl

end HRC
end
