import Mathlib

theorem Conjectures.PrimeCertificates.Terndet17090773348976711399168921499956428058 : ∃ a b c d e f : ℤ, 10 ^ 11 < a ∧ 10 ^ 11 < b ∧ 10 ^ 11 < c ∧ 10 ^ 11 < d ∧ 10 ^ 11 < e ∧ 10 ^ 11 < f ∧ a * b * c + 2 * d * e * f - a * f ^ 2 - b * e ^ 2 - c * d ^ 2 = 17090773348976711399168921499956428058225404864448804 :=
  ⟨249948410400001669, 381151466085986119, 220933125423314257, 437429054888340239, 491862730120464133, 393090341394344761, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
