import Mathlib

theorem Conjectures.PrimeCertificates.Hyperdet53674373951506246481825334467942939426 : ∃ a b c d e f g h : ℤ, 10 ^ 11 < a ∧ 10 ^ 11 < b ∧ 10 ^ 11 < c ∧ 10 ^ 11 < d ∧ 10 ^ 11 < e ∧ 10 ^ 11 < f ∧ 10 ^ 11 < g ∧ 10 ^ 11 < h ∧ a ^ 2 * h ^ 2 + b ^ 2 * g ^ 2 + c ^ 2 * f ^ 2 + d ^ 2 * e ^ 2 - 2 * (a * b * g * h + a * c * f * h + a * d * e * h + b * c * f * g + b * d * e * g + c * d * e * f) + 4 * (a * d * f * g + b * c * e * h) = 536743739515062464818253344679429394262334831567716 :=
  ⟨2431591587877, 8323838797837, 2568142395953, 7806817006099, 7507683152339, 2862405002869, 4219344427189, 2383034817979, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
