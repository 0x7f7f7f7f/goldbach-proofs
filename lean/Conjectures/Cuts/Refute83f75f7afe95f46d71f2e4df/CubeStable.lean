import Conjectures.Cuts.Refute83f75f7afe95f46d71f2e4df.CubeOrbit

open Finset
open scoped BigOperators

noncomputable section
namespace EG02
namespace Cube

variable {P : ℕ} [Fact P.Prime]

/-- Transfer the cancellation of a mean to a slowly varying real weight. -/
theorem stable {ι : Type} {s : Finset ι} (hs : s.Nonempty) (w f : ι → ℝ)
    {a Z L B : ℝ} (ha : |a| ≤ Z) (hw : ∀ j ∈ s, |w j - a| ≤ L)
    (hf : ∀ j ∈ s, |f j| ≤ 1) (hb : |𝔼 j ∈ s, f j| ≤ B) :
    |𝔼 j ∈ s, w j * f j| ≤ Z * B + L := by
  have h : (𝔼 j ∈ s, w j * f j) =
      a * (𝔼 j ∈ s, f j) + (𝔼 j ∈ s, (w j - a) * f j) := by
    rw [mul_expect, ← expect_add_distrib]
    apply expect_congr rfl
    intro j _
    ring
  rw [h]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
  · refine (abs_expect_le _ _).trans (expect_le hs ?_)
    intro j hj
    rw [abs_mul]
    exact (mul_le_mul (hw j hj) (hf j hj) (abs_nonneg _)
      ((abs_nonneg _).trans (hw j hj))).trans_eq (mul_one L)

theorem aligned_weight {t u v w b : ℕ} (ht : 0 < t) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (hpos : 0 < b) (htb : t.Coprime b) (hub : u ∣ b) (hvb : v ∣ b) (hwb : w ∣ b)
    {Z : ℝ} {ρ : ZMod P → ℝ} (hZ : 1 ≤ Z) (hρ : ∀ x, |ρ x| ≤ Z)
    (hρ' : ∀ x, |ρ (x+1)-ρ x| ≤ 100*Z^2/P) (h k : ZMod P) :
    |𝔼 x : ZMod P, face ρ h k x * aligned t u v w h k x| ≤
      408 * Z^5 * ((t*b : ℕ) : ℝ) / P := by
  have hz : 0 ≤ Z := zero_le_one.trans hZ
  rw [orbit ht b]
  refine (abs_expect_le _ _).trans ?_
  calc
    _ ≤ 𝔼 x : ZMod P, (Z^4 * boundary (t*b) h k x + 400 * Z^5 * ((t*b : ℕ) : ℝ) / P) := by
      apply expect_le_expect
      intro x _
      refine stable (nonempty_range_iff.mpr ht.ne')
        (fun j => face ρ h k (x + ((j*b : ℕ) : ZMod P)))
        (fun j => aligned t u v w h k (x + ((j*b : ℕ) : ZMod P)))
        (face_abs hρ h k x) ?_ (fun j _ => aligned_abs ht hu hv hw _ _ _)
        (aligned_mean ht hu hv hw htb hub hvb hwb h k x)
      intro j hj
      refine (face_delta hρ hρ' h k x (j*b)).trans ?_
      have hm := Nat.mul_le_mul_right b (mem_range.mp hj).le
      gcongr
    _ ≤ 408 * Z^5 * ((t*b : ℕ) : ℝ) / P := by
      rw [expect_add_distrib, Fintype.expect_const, ← mul_expect]
      have hb := expect_boundary (Nat.mul_pos ht hpos) h k
      have hz' : Z^4 ≤ Z^5 := pow_le_pow_right₀ hZ (by decide)
      calc
        _ ≤ Z^5 * (8 * ((t*b : ℕ) : ℝ) / P) + 400 * Z^5 * ((t*b : ℕ) : ℝ) / P := by
          exact add_le_add (mul_le_mul hz' hb (expect_nonneg fun _ _ =>
            boundary_nonneg _ _ _ _) (by positivity)) le_rfl
        _ = _ := by ring

/-- Each of the three other moduli only needs to be coprime to the first. -/
theorem weighted_good {Y d t u v w : ℕ} {D : Finset ℕ} (h : Family Y d D)
    (ht : t ∈ D) (hu : u ∈ good D t) (hv : v ∈ good D t) (hw : w ∈ good D t)
    {Z : ℝ} {ρ : ZMod P → ℝ} (hZ : 1 ≤ Z) (hρ : ∀ x, |ρ x| ≤ Z)
    (hρ' : ∀ x, |ρ (x+1)-ρ x| ≤ 100*Z^2/P) (i j : ZMod P) :
    |𝔼 x : ZMod P, face ρ i j x * aligned t u v w i j x| ≤
      408 * Z^5 * (d:ℝ)^4 / P := by
  obtain ⟨hu,hu'⟩ := mem_filter.mp hu
  obtain ⟨hv,hv'⟩ := mem_filter.mp hv
  obtain ⟨hw,hw'⟩ := mem_filter.mp hw
  have hb : 0 < u*v*w := Nat.mul_pos (Nat.mul_pos (h.pos hu) (h.pos hv)) (h.pos hw)
  have hc : t.Coprime (u*v*w) := (hu'.mul_right hv').mul_right hw'
  have he : t*(u*v*w) ≤ d^4 := calc
    _ ≤ d*(d*d*d) := Nat.mul_le_mul (h _ ht).2.1
      (Nat.mul_le_mul (Nat.mul_le_mul (h _ hu).2.1 (h _ hv).2.1) (h _ hw).2.1)
    _ = _ := by ring
  refine (aligned_weight (h.pos ht) (h.pos hu) (h.pos hv) (h.pos hw) hb hc
    (dvd_mul_of_dvd_left (dvd_mul_right u v) w)
    (dvd_mul_of_dvd_left (dvd_mul_left v u) w)
    (dvd_mul_left w (u*v)) hZ hρ hρ' i j).trans ?_
  have he' : ((t*(u*v*w):ℕ):ℝ) ≤ (d:ℝ)^4 := by exact_mod_cast he
  gcongr

end Cube
end EG02
