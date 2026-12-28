import Conjectures.TriangleLogSaving.Rv01.CLowTape

noncomputable section
namespace TriangleRv01.Low
open Finset Real Osc
open scoped Classical
variable {D : Type} [Fintype D] {n : D → ℕ} {a : D → ℂ} {B : ℝ}

namespace Prefix

lemma moved (h : Prefix n a B) {L : ℝ} (hL : 0 ≤ L)
    (hs : ∀ i, a i ≠ 0 → Real.log (n i) ≤ L)
    {r : ℝ} (hr : |r| ≤ 40) :
    Prefix n (fun i => a i * cis (-r * Real.log (n i))) (B*(1+40*L)) := by
  intro t
  rcases t with _ | t
  · have h1 := h.nn
    simp
    positivity
  have hs' : ∀ i, (if n i ≤ t then a i else 0) ≠ 0 → Real.log (n i) ≤ L := by
    intro i hi
    exact hs i fun he => hi (by simp [he])
  have he := (h.cut t).apply hL (by norm_num : (0:ℝ) ≤ 40) hs'
    (fun s => cis (-r*s)) (fun _ _ => (cis_norm _).le) (by
      intro s t _ hu _
      refine (cis_lip _ _).trans ?_
      rw [← mul_sub,abs_mul,abs_neg,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hu)]
      exact mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr hu))
  simpa only [smul_eq_mul,ite_mul,zero_mul,Nat.lt_succ_iff] using he

lemma larger (h : Prefix n a B) {U : ℝ} (hu : B ≤ U) : Prefix n a U :=
  fun t => (h t).trans hu

lemma moments (h : Prefix n a B) {L : ℝ} (hL : 1 ≤ L)
    (hs : ∀ i, a i ≠ 0 → Real.log (n i) ≤ L) :
    ‖∑ i, a i‖ ≤ B*(3*L^2) ∧
    ‖∑ i, a i * (Real.log (n i):ℂ)‖ ≤ B*(3*L^2) ∧
    ‖∑ i, a i * (Real.log (n i):ℂ)^2‖ ≤ B*(3*L^2) := by
  have h1 : 0 ≤ L := by linarith
  have h2 : L ≤ L^2 := by nlinarith
  constructor
  · have ha := h.apply h1 (le_refl (0:ℝ)) hs (fun _ => (1:ℂ))
      (M:=1) (fun _ _ => (norm_one.le)) (by intros; simp)
    simpa only [smul_eq_mul,mul_one] using ha.trans
      (mul_le_mul_of_nonneg_left (show 1+0*L ≤ 3*L^2 by linarith) h.nn)
  constructor
  · have ha := h.apply h1 (zero_le_one : (0:ℝ) ≤ 1) hs (fun x => (x:ℂ))
      (M:=L) (by
        intro t ht
        rw [Complex.norm_real,Real.norm_of_nonneg ht.1]
        exact ht.2) (by
        intro s t _ hh _
        rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm,
          abs_of_nonneg (sub_nonneg.mpr hh),one_mul])
    exact ha.trans (mul_le_mul_of_nonneg_left (by linarith) h.nn)
  have ha := h.apply h1 (by positivity : 0 ≤ 2*L) hs (fun x => (x:ℂ)^2)
    (M:=L^2) (by
      intro t ht
      rw [norm_pow,Complex.norm_real,Real.norm_of_nonneg ht.1]
      exact pow_le_pow_left₀ ht.1 ht.2 2) (by
      intro s t h0 h1 h2
      rw [← Complex.ofReal_pow,← Complex.ofReal_pow,← Complex.ofReal_sub,
        Complex.norm_real,Real.norm_eq_abs,abs_sub_comm,abs_of_nonneg
          (sub_nonneg.mpr (pow_le_pow_left₀ h0 h1 2)),sq_sub_sq]
      exact mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr h1))
  exact ha.trans (mul_le_mul_of_nonneg_left (by linarith) h.nn)

end Prefix
end TriangleRv01.Low
