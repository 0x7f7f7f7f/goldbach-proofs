import Mathlib

theorem Conjectures.PrimeCertificates.Terndet91977146738513011939084515576771236726 : ∃ a b c d e f : ℤ, 10 ^ 11 < a ∧ 10 ^ 11 < b ∧ 10 ^ 11 < c ∧ 10 ^ 11 < d ∧ 10 ^ 11 < e ∧ 10 ^ 11 < f ∧ a * b * c + 2 * d * e * f - a * f ^ 2 - b * e ^ 2 - c * d ^ 2 = 9197714673851301193908451557677123672651460799754524 :=
  ⟨432192401968184981, 262571348042954581, 414045603778053011, 466306705851672311, 467157868512485797, 479838158006691833, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
