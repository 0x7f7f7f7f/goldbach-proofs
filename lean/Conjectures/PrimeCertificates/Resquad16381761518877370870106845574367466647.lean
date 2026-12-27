import Mathlib

theorem Conjectures.PrimeCertificates.Resquad16381761518877370870106845574367466647 : ∃ a b c d : ℤ, 10 ^ 11 < a ∧ 10 ^ 11 < b ∧ 10 ^ 11 < c ∧ 10 ^ 11 < d ∧ (b - d) ^ 2 + (a - c) * (a * d - b * c) = 16381761518877370870106845574367466647156989508013036 :=
  ⟨367225251605925917, 200818331553460921, 229193184813603691, 448517718823725091, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
