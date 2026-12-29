import Conjectures.TriangleLogSaving.Hd04.FPAffine
import Conjectures.TriangleLogSaving.Hd04.FPLcm
import Conjectures.TriangleLogSaving.Hd04.FPRoots

/-! Distinct points with fixed linear form lie on one sieved progression. -/

open Finset

namespace HD04.FP

def Fits (H X Y z m a b c e : ℕ) (x : ℕ × ℕ) : Prop :=
  x.1 ≤ 10*X ∧ m = 3*x.1+z*x.2 ∧ Nat.gcd x.1 x.2 ≤ H ∧
  a ∣ x.1 ∧ b ∣ x.2 ∧ c ∣ 3*x.1+(z-1)*x.2 ∧ e ∣ 2*x.1+z*x.2 ∧
  ∀ p : ℕ, p.Prime → p ≤ Y → ¬ p ∣ a*b*c*e →
    ¬ p ∣ x.1 ∧ ¬ p ∣ x.2 ∧ ¬ p ∣ 3*x.1+(z-1)*x.2 ∧ ¬ p ∣ 2*x.1+z*x.2

lemma difference {H X Y z m a b c e : ℕ} {x y : ℕ × ℕ} (hz : 4 ≤ z)
    (hx : Fits H X Y z m a b c e x) (hy : Fits H X Y z m a b c e y) :
    step a b c e ∣ 3*x.1 - 3*y.1 := by
  obtain ⟨_,hmx,_,hax,hbx,hcx,hex,_⟩ := hx
  obtain ⟨_,hmy,_,hay,hby,hcy,hey,_⟩ := hy
  refine Nat.lcm_dvd (Nat.lcm_dvd (Nat.lcm_dvd ?_ ?_) ?_) ?_
  · exact Nat.dvd_sub (dvd_mul_of_dvd_right hax 3) (dvd_mul_of_dvd_right hay 3)
  · rw [show 3*x.1 - 3*y.1 = z*y.2 - z*x.2 by omega]
    exact Nat.dvd_sub (dvd_mul_of_dvd_right hby z) (dvd_mul_of_dvd_right hbx z)
  · rw [show 3*x.1 - 3*y.1 = (shift z m + 3*x.1) - (shift z m + 3*y.1) by omega,
      point_eq hz hmx, point_eq hz hmy]
    exact Nat.dvd_sub (dvd_mul_of_dvd_right hcx z) (dvd_mul_of_dvd_right hcy z)
  · have h₁ := tri_eq hmx
    have h₂ := tri_eq hmy
    rw [show 3*x.1 - 3*y.1 = 3*(2*y.1+z*y.2) - 3*(2*x.1+z*x.2) by omega]
    exact Nat.dvd_sub (dvd_mul_of_dvd_right hey 3) (dvd_mul_of_dvd_right hex 3)

lemma modulus_bound {H X Y z Z m a b c e : ℕ} {x : ℕ × ℕ} (hz : 4 ≤ z)
    (hz' : z ≤ 2*Z) (hm : 0 < m) (hD : 0 < a*b*c*e) (hx : Fits H X Y z m a b c e x) :
    a*b*c*e ≤ step a b c e * ((2*Z+2)*H)^6 := by
  obtain ⟨_,hmx,hg,hax,hbx,hcx,hex,_⟩ := hx
  refine step_lower hz hz' hD ?_ hg hax hbx hcx hex
  by_cases hu : 0 < x.1
  · exact Nat.gcd_pos_of_pos_left _ hu
  apply Nat.gcd_pos_of_pos_right
  by_contra! hv
  simp only [Nat.eq_zero_of_le_zero hv, mul_zero, add_zero] at hmx
  omega

lemma progression {H X Y z m a b c e : ℕ} {S : Finset (ℕ × ℕ)} (hz : 4 ≤ z)
    (hne : S.Nonempty) (hS : ∀ x ∈ S, Fits H X Y z m a b c e x) :
    ∃ (d : ℕ) (I : Finset ℕ), I ⊆ range (30*X / step a b c e + 1) ∧ S.card = I.card ∧
      ∀ i ∈ I, ∃ x ∈ S, d + step a b c e * i = 3*x.1 := by
  obtain ⟨y,hy,hmin⟩ := S.exists_min_image (fun x => 3*x.1) hne
  let L := step a b c e
  let d := 3*y.1
  let f := fun x : ℕ × ℕ => (3*x.1-d)/L
  have hf (x) (hx : x ∈ S) : d + L * f x = 3*x.1 := by
    have hd : L ∣ 3*x.1 - d := difference hz (hS _ hx) (hS _ hy)
    rw [show f x = (3*x.1-d)/L from rfl, Nat.mul_div_cancel' hd]
    exact Nat.add_sub_of_le (hmin x hx)
  refine ⟨d,S.image f,?_,?_,?_⟩
  · intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    have h := (hS _ hx).1
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
      (show 3*x.1-d ≤ 30*X by omega)))
  · symm
    apply card_image_of_injOn
    intro x hx w hw he
    have ht : 3*x.1 = 3*w.1 :=
      (hf x hx).symm.trans ((congrArg (fun j => d + L*j) he).trans (hf w hw))
    have hx' := (hS _ hx).2.1
    have hw' := (hS _ hw).2.1
    exact Prod.ext (by omega) (Nat.eq_of_mul_eq_mul_left (by omega : 0 < z) (by omega))
  · intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact ⟨x,hx,hf x hx⟩

lemma exceptional_pos {z m D : ℕ} (hz : 4 ≤ z) (hm : 0 < m) (hd : 0 < D) :
    0 < exceptional z m D := by
  have hz' : 0 < z-1 := by omega
  have hz₀ : 0 < z := by omega
  unfold exceptional
  positivity

theorem point_sieve {H X Y z m a b c e : ℕ} {S : Finset (ℕ × ℕ)}
    (hY : 2 ≤ Y) (hz : 4 ≤ z) (hm : 0 < m) (hD : 0 < a*b*c*e)
    (hne : S.Nonempty) (hS : ∀ x ∈ S, Fits H X Y z m a b c e x) :
    (S.card : ℝ) ≤ FourSieve.C * FourSieve.W (exceptional z m (a*b*c*e)) * ↑(30*X / step a b c e + 1) /
        (Real.log Y)^4 + FourSieve.C * (Y : ℝ)^16 := by
  obtain ⟨d,I,hI,hcard,hi⟩ := progression hz hne hS
  rw [hcard]
  apply affine_sieve Y _ _ (shift z m + d) (step a b c e) hY (exceptional_pos hz hm hD)
    I hI (roots z m)
  intro p hp hpy hpr hn
  have h := good_of_prime hpr hp hn
  refine ⟨fun hd => h.nd (hd.trans (step_dvd _ _ _ _)), roots_valid hz h, ?_⟩
  intro i hmem
  obtain ⟨x,hx,heq⟩ := hi i hmem
  obtain ⟨_,hmx,_,_,_,_,_,hx'⟩ := hS _ hx
  rw [Nat.add_assoc, heq]
  exact roots_avoid hz h hmx (hx' p hpr hpy h.nd)

end HD04.FP
