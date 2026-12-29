import Conjectures.Cuts.Refute83f75f7afe95f46d71f2e4df.FactorMass

open Finset Filter Real
noncomputable section
namespace EG02


/-- A family of thin products at the cutoff, thinned further only to cap its mass. -/
structure Thin (Y d : ℕ) (D : Finset ℕ) : Prop where
  shape : ∀ t ∈ D, d < 2*t ∧ t ≤ d ∧
    ∃ i j : ℕ, i.Prime ∧ j.Prime ∧ Y^52 < i ∧ i < j ∧ t = i*j
  lower : 1 / (200000000 * log Y) ≤ mass D
  upper : mass D ≤ 1

variable {Y d : ℕ} {D : Finset ℕ}

theorem Thin.pos (h : Thin Y d D) (hy : 2 ≤ Y) : 0 < mass D :=
  lt_of_lt_of_le (one_div_pos.mpr (mul_pos (by norm_num)
    (Real.log_pos (by exact_mod_cast hy)))) h.lower

private def compWin (d i : ℕ) := win ((d : ℝ) / (2*i))

private theorem win_bounds (_hy : 2 ≤ Y) (hl : 2*Y^125 ≤ d) (hu : d ≤ Y^126)
    {i : ℕ} (hi : i ∈ band Y 52 56) :
    (Y:ℝ)^69 ≤ (d:ℝ) / (2*i) ∧ 2 * ((d:ℝ) / (2*i)) ≤ (Y:ℝ)^74 := by
  obtain ⟨hp,h1,h2⟩ := mem_band.mp hi
  have hpos : 0 < (i:ℝ) := by exact_mod_cast hp.pos
  constructor
  · rw [le_div_iff₀ (by positivity)]
    have ht : Y^69 * (2*i) ≤ d := by
      calc
        _ ≤ Y^69 * (2*Y^56) := by gcongr
        _ = 2*Y^125 := by rw [mul_left_comm, ← pow_add]
        _ ≤ d := hl
    exact_mod_cast ht
  · rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    have ht : 2*d ≤ Y^74 * (2*i) := by
      calc
        _ ≤ 2*Y^126 := Nat.mul_le_mul_left _ hu
        _ = Y^74 * (2*Y^52) := by rw [mul_left_comm (Y^74), ← pow_add]
        _ ≤ Y^74 * (2*i) := by gcongr
    exact_mod_cast ht

private theorem compWin_spec (hy : 2 ≤ Y) (hl : 2*Y^125 ≤ d) (hu : d ≤ Y^126)
    {i j : ℕ} (hi : i ∈ band Y 52 56) (hj : j ∈ compWin d i) :
    j.Prime ∧ i < j ∧ d < 2*(i*j) ∧ i*j ≤ d := by
  have hb := win_bounds hy hl hu hi
  obtain ⟨hpr,lt,le⟩ := (mem_win ((by positivity : (0:ℝ) ≤ (Y:ℝ)^69).trans hb.1) j).mp hj
  have hp := (mem_band.mp hi).1.pos
  have hpos : 0 < (i:ℝ) := by exact_mod_cast hp
  rw [div_lt_iff₀ (by positivity)] at lt
  have hleft : d < 2*(i*j) := by
    exact_mod_cast (show (d:ℝ) < 2*(i*(j:ℝ)) from lt.trans_eq (by ring))
  have hij : i < j := by
    by_contra! hji
    have hi' := (mem_band.mp hi).2.2
    have h1 := Nat.mul_le_mul hi' (hji.trans hi')
    rw [← pow_add] at h1
    have h2 := h1.trans (Nat.pow_le_pow_right (by omega) (by decide : 56+56 ≤ 125))
    exact hleft.not_ge ((Nat.mul_le_mul_left 2 h2).trans hl)
  refine ⟨hpr,hij,hleft,?_⟩
  · rw [← mul_div_assoc, le_div_iff₀ (by positivity)] at le
    have : (i:ℝ)*j ≤ d := by linarith
    exact_mod_cast this

theorem thin_exists (hy : 2 ≤ Y) (hl : 2*Y^125 ≤ d) (hu : d ≤ Y^126)
    (hlog : 1 ≤ log Y) (hs : PrimeSupply Y) : ∃ D, Thin Y d D := by
  let S := appendPrimes (band Y 52 56) (compWin d)
  have shape : ∀ t ∈ S, d < 2*t ∧ t ≤ d ∧
      ∃ i j : ℕ, i.Prime ∧ j.Prime ∧ Y^52 < i ∧ i < j ∧ t = i*j := by
    intro t ht
    obtain ⟨i,hi,j,hj,rfl⟩ := mem_appendPrimes.mp ht
    obtain ⟨h1,h2,h3,h4⟩ := compWin_spec hy hl hu hi hj
    exact ⟨h3,h4,i,j,(mem_band.mp hi).1,h1,(mem_band.mp hi).2.1,h2,rfl⟩
  have hmass : 1/(200000000 * log Y) ≤ mass S := by
    have hh : 1 ≤ (Y:ℝ) := by exact_mod_cast (show 1 ≤ Y by omega)
    have hlog' : 0 < log Y := by linarith
    calc
      1/(200000000 * log Y) = smallC * (1/(10000 * log Y)) := by
        rw [smallC];ring
      _ ≤ mass (band Y 52 56) * (1/(10000 * log Y)) :=
        mul_le_mul_of_nonneg_right (hs.band_lower hy (by decide) (by decide) (by decide))
          (by positivity)
      _ ≤ mass S := by
        unfold S
        rw [mass_appendPrimes _ _ (fun i hi => (mem_band.mp hi).1.pos) (by
          intro i hi j hj
          have ht := compWin_spec hy hl hu hi hj
          exact ⟨ht.1, ht.2.1⟩)]
        unfold mass
        rw [sum_mul]
        refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hb := win_bounds hy hl hu hi
        exact hs _ ((le_self_pow₀ hh (by decide : 69 ≠ 0)).trans hb.1)
          (hb.2.trans (pow_le_pow_right₀ hh (by decide : 74 ≤ 2000)))
  have hh : 0 < log Y := by linarith
  obtain ⟨D,hD,h1,h2⟩ := mass_cut (by positivity) (by
    rw [div_le_iff₀ (by positivity)];linarith) hmass (by
      intro t ht
      obtain ⟨_,_,i,j,hi,hj,_,_,rfl⟩ := shape t ht
      exact (show 2 ≤ i from hi.one_lt).trans (Nat.le_mul_of_pos_right _ hj.pos))
  exact ⟨D,fun t ht => shape t (hD ht),h1,h2⟩

end EG02
