import Conjectures.GaussianBeal.QuarticEleven.AreaScan
import Conjectures.Erdos.Oai14Beal.EisensteinPart01

-- Adapted to exponent eleven from rtchou67, GaussianBeal.QuarticSevenHigh.AreaCube.

/-
SPDX-License-Identifier: Apache-2.0
The unit rotation and absorption below adapt the proof in
Conjectures.Erdos.Oai14Beal.EisensteinPart01 (OpenAI/math).
-/
namespace Q11H

open OAI.NumberTheory.Beal
open QuadraticAlgebra Eisenstein
private theorem rotate (a : Eisenstein) :
    ∃ b : Eisenstein, Even b.im ∧ b ^ 3 = a ^ 3 := by
  simp only [Int.even_iff]
  by_cases hi : a.im % 2 = 0
  · exact ⟨a, hi, rfl⟩
  by_cases hr : a.re % 2 = 0
  · refine ⟨ω * (ω * a), ?_, ?_⟩
    · simp; omega
    · rw [mul_pow, mul_pow, omega_cube, one_mul, one_mul]
  · refine ⟨ω * a, ?_, ?_⟩
    · simp; omega
    · rw [mul_pow, omega_cube, one_mul]

private lemma even_im_mul {a b : Eisenstein} (ha : Even a.im) (hb : Even b.im) :
    Even (a * b).im := by
  rw [im_mul]
  exact ((hb.mul_left _).add (ha.mul_right _)).add (hb.mul_left _)

private lemma absorb {α : Eisenstein} (hr : Odd α.re) (hi : Even α.im)
    {a : Eisenstein} (ha : Associated (a ^ 3) α) :
    ∃ b : Eisenstein, Even b.im ∧ α = b ^ 3 := by
  obtain ⟨b, hb, hb'⟩ := rotate a
  obtain ⟨u, hu⟩ := ha.symm
  rw [← hb'] at hu
  have h : (α * (u : Eisenstein)).im % 2 = 0 := by
    rw [hu, pow_succ, sq]
    exact Int.even_iff.mp (even_im_mul (even_im_mul hb hb) hb)
  rw [Int.odd_iff] at hr
  rw [Int.even_iff] at hi
  rcases unit_cases u.isUnit with he | he | he | he | he | he <;> rw [he] at h hu
  · rw [mul_one] at hu
    exact ⟨b, hb, hu⟩
  · refine ⟨-b, ?_, ?_⟩
    · rw [im_neg]; exact hb.neg
    · rw [(by decide : Odd 3).neg_pow, ← hu, mul_neg_one, neg_neg]
  all_goals simp [sq] at h
  all_goals omega


private lemma parities {x y r : ℤ} (hc : IsCoprime x y)
    (he : x^2 + 3*y^2=r^3) : Odd (x+y) ∧ Odd (x^2+3*y^2) := by
  have o := QuarticCube.odd_or_odd hc
  have p := QuarticCube.sq8 x
  have q := QuarticCube.sq8 y
  have h : r^3 % 8 ≠ 4 := by
    have h₁ : 0 ≤ r % 8 := by omega
    have h₂ : r % 8 ≤ 7 := by omega
    rw [QuarticCube.pow_rem]
    interval_cases r % 8 <;> decide
  rw [Int.odd_iff,Int.odd_iff] at o ⊢
  omega

private lemma param {x y r : ℤ} (hc : IsCoprime x (3*y^2))
    (he : x^2+3*y^2=r^3) :
    ∃ u v : ℤ, IsCoprime u v ∧ Odd (u-v) ∧ y=3*v*(u-v)*(u+v) := by
  have hc' : IsCoprime x y := hc.of_isCoprime_of_dvd_right
    (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)) _)
  obtain ⟨odd,odd'⟩ := parities hc' he
  let α : Eisenstein := ⟨x+y,2*y⟩
  have hn : α.norm = x^2+3*y^2 := by simp only [α,norm_def]; ring
  have ht : ((2*x : ℤ) : Eisenstein) = star α + α * 1 := by
    ext <;> simp [α] <;> ring
  have hcα : IsCoprime α.norm (2*x) := by
    rw [hn]
    refine (Int.isCoprime_two_right.mpr odd').mul_right ?_
    rw [add_comm,pow_two x]
    exact hc.symm.add_mul_right_left x
  have hcast : IsCoprime (α.norm : Eisenstein) ((2*x : ℤ) : Eisenstein) :=
    hcα.map (Int.castRingHom Eisenstein)
  rw [cast_norm,ht] at hcast
  have hconj : IsCoprime α (star α) := hcast.of_mul_left_left.of_add_mul_left_right
  have hcube : α * star α = (r:Eisenstein)^3 := by rw [← cast_norm,hn,he,Int.cast_pow]
  obtain ⟨a,ha⟩ := exists_associated_pow_of_mul_eq_pow' hconj hcube
  obtain ⟨b,hb,hb'⟩ := absorb (α:=α) odd (even_two_mul _) ha
  rw [hb',star_pow,IsCoprime.pow_iff (by decide) (by decide)] at hconj
  obtain ⟨v,hv⟩ := even_iff_two_dvd.mp hb
  have hco := coprime_coord hconj
  rw [hv] at hco
  have hr : Odd b.re := Int.isCoprime_two_right.mp hco.of_mul_right_left
  refine ⟨b.re-v,v,?_,?_,?_⟩
  · simpa [sub_eq_add_neg] using hco.of_mul_right_right.add_mul_left_left (-1)
  · rw [Int.odd_iff] at hr ⊢
    omega
  · have him : 2*y = (b^3).im := congrArg im hb'
    simp [pow_succ,hv] at him
    apply mul_left_cancel₀ (by decide : (2:ℤ)≠0)
    linear_combination him

theorem no_cube {x r t : ℤ} (ht : 0 < t.natAbs) (hu : t.natAbs ≤ 12)
    (hc : IsCoprime x ((3*t^2)^11)) (he : x^2 + (3*t^2)^11 = r^3) :
    False := by
  rw [show (3*t^2)^11=3*(243*t^11)^2 by ring] at hc he
  obtain ⟨u,v,hc,ho,h⟩ := param hc he
  have hm : IsCoprime v (u-v) := by
    simpa [sub_eq_add_neg] using hc.symm.add_mul_left_right (-1)
  have hp : IsCoprime v (u+v) := by
    simpa using hc.symm.add_mul_left_right 1
  have hd : IsCoprime (u-v) (u+v) := by
    rw [show u+v=2*v+(u-v)*1 by ring,IsCoprime.add_mul_left_right_iff]
    exact (Int.isCoprime_two_right.mpr ho).mul_right hm.symm
  refine progression ht hu hm hp hd ?_ (by ring)
  apply mul_left_cancel₀ (by decide : (3:ℤ)≠0)
  linear_combination -h

end Q11H
