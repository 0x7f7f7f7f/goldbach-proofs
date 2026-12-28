import Mathlib

def Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM : ∀ A B C D E F G H : ℤ, Matrix (Fin 8) (Fin 8) ℤ := fun A B C D E F G H => (Matrix.of ![![A, -H, -G + H, -F + G - 8 * H, -E + F - 8 * G + 9 * H, -D + E - 8 * F + 9 * G - 44 * H, -C + D - 8 * E + 9 * F - 44 * G + 54 * H, -B + C - 8 * D + 9 * E - 44 * F + 54 * G - 208 * H], ![B, A + 4 * H, 4 * G - 5 * H, 4 * F - 5 * G + 33 * H, 4 * E - 5 * F + 33 * G - 44 * H, 4 * D - 5 * E + 33 * F - 44 * G + 185 * H, 4 * C - 5 * D + 33 * E - 44 * F + 185 * G - 260 * H, 4 * B - 5 * C + 33 * D - 44 * E + 185 * F - 260 * G + 886 * H], ![C, B + 10 * H, A + 10 * G - 6 * H, 10 * F - 6 * G + 75 * H, 10 * E - 6 * F + 75 * G - 57 * H, 10 * D - 6 * E + 75 * F - 57 * G + 396 * H, 10 * C - 6 * D + 75 * E - 57 * F + 396 * G - 355 * H, 10 * B - 6 * C + 75 * D - 57 * E + 396 * F - 355 * G + 1820 * H], ![D, C - 10 * H, B - 10 * G + 20 * H, A - 10 * F + 20 * G - 86 * H, -10 * E + 20 * F - 86 * G + 165 * H, -10 * D + 20 * E - 86 * F + 165 * G - 497 * H, -10 * C + 20 * D - 86 * E + 165 * F - 497 * G + 936 * H, -10 * B + 20 * C - 86 * D + 165 * E - 497 * F + 936 * G - 2435 * H], ![E, D - 15 * H, C - 15 * G + 5 * H, B - 15 * F + 5 * G - 100 * H, A - 15 * E + 5 * F - 100 * G + 49 * H, -15 * D + 5 * E - 100 * F + 49 * G - 495 * H, -15 * C + 5 * D - 100 * E + 49 * F - 495 * G + 313 * H, -15 * B + 5 * C - 100 * D + 49 * E - 495 * F + 313 * G - 2184 * H], ![F, E + 6 * H, D + 6 * G - 21 * H, C + 6 * F - 21 * G + 53 * H, B + 6 * E - 21 * F + 53 * G - 154 * H, A + 6 * D - 21 * E + 53 * F - 154 * G + 313 * H, 6 * C - 21 * D + 53 * E - 154 * F + 313 * G - 819 * H, 6 * B - 21 * C + 53 * D - 154 * E + 313 * F - 819 * G + 1561 * H], ![G, F + 7 * H, E + 7 * G - H, D + 7 * F - G + 35 * H, C + 7 * E - F + 35 * G - 10 * H, B + 7 * D - E + 35 * F - 10 * G + 154 * H, A + 7 * C - D + 35 * E - 10 * F + 154 * G - 65 * H, 7 * B - C + 35 * D - 10 * E + 154 * F - 65 * G + 637 * H], ![H, G - H, F - G + 8 * H, E - F + 8 * G - 9 * H, D - E + 8 * F - 9 * G + 44 * H, C - D + 8 * E - 9 * F + 44 * G - 54 * H, B - C + 8 * D - 9 * E + 44 * F - 54 * G + 208 * H, A - B + 8 * C - 9 * D + 44 * E - 54 * F + 208 * G - 273 * H]])

def Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP : Matrix (Fin 8) (Fin 8) ℤ := (Matrix.of ![![1, -2, 4, -8, 16, -32, 64, -128], ![0, 1, -4, 12, -32, 80, -192, 448], ![0, 0, 1, -6, 24, -80, 240, -672], ![0, 0, 0, 1, -8, 40, -160, 560], ![0, 0, 0, 0, 1, -10, 60, -280], ![0, 0, 0, 0, 0, 1, -12, 84], ![0, 0, 0, 0, 0, 0, 1, -14], ![0, 0, 0, 0, 0, 0, 0, 1]])

def Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp : ∀ A B C D E F G H : ℤ, Matrix (Fin 8) (Fin 8) ℤ := fun A B C D E F G H => (Matrix.of ![![A + 2 * B + 4 * C + 8 * D + 16 * E + 32 * F + 64 * G + 128 * H, 17 * (-H), 17 * (-G + 3 * H), 17 * (-F + 5 * G - 16 * H), 17 * (-E + 7 * F - 26 * G + 77 * H), 17 * (-D + 9 * E - 40 * F + 129 * G - 356 * H), 17 * (-C + 11 * D - 58 * E + 209 * F - 614 * G + 1606 * H), 17 * (-B + 13 * C - 80 * D + 325 * E - 1032 * F + 2834 * G - 7112 * H)], ![B + 4 * C + 12 * D + 32 * E + 80 * F + 192 * G + 448 * H, (A + 2 * B + 4 * C + 8 * D + 16 * E + 32 * F + 64 * G + 128 * H) + 17 * (-12 * H), 17 * (-12 * G + 35 * H), 17 * (-12 * F + 59 * G - 189 * H), 17 * (-12 * E + 83 * F - 307 * G + 908 * H), 17 * (-12 * D + 107 * E - 473 * F + 1522 * G - 4195 * H), 17 * (-12 * C + 131 * D - 687 * E + 2468 * F - 7239 * G + 18916 * H), 17 * (-12 * B + 155 * C - 949 * D + 3842 * E - 12175 * F + 33394 * G - 83738 * H)], ![C + 6 * D + 24 * E + 80 * F + 240 * G + 672 * H, (B + 4 * C + 12 * D + 32 * E + 80 * F + 192 * G + 448 * H) + 17 * (-42 * H), (A + 2 * B + 4 * C + 8 * D + 16 * E + 32 * F + 64 * G + 128 * H) + 17 * (-42 * G + 114 * H), 17 * (-42 * F + 198 * G - 637 * H), 17 * (-42 * E + 282 * F - 1033 * G + 3045 * H), 17 * (-42 * D + 366 * E - 1597 * F + 5111 * G - 14044 * H), 17 * (-42 * C + 450 * D - 2329 * E + 8305 * F - 24266 * G + 63257 * H), 17 * (-42 * B + 534 * C - 3229 * D + 12963 * E - 40876 * F + 111789 * G - 279788 * H)], ![D + 8 * E + 40 * F + 160 * G + 560 * H, (C + 6 * D + 24 * E + 80 * F + 240 * G + 672 * H) + 17 * (-66 * H), (B + 4 * C + 12 * D + 32 * E + 80 * F + 192 * G + 448 * H) + 17 * (-66 * G + 156 * H), (A + 2 * B + 4 * C + 8 * D + 16 * E + 32 * F + 64 * G + 128 * H) + 17 * (-66 * F + 288 * G - 942 * H), 17 * (-66 * E + 420 * F - 1518 * G + 4445 * H), 17 * (-66 * D + 552 * E - 2358 * F + 7481 * G - 20451 * H), 17 * (-66 * C + 684 * D - 3462 * E + 12197 * F - 35413 * G + 91952 * H), 17 * (-66 * B + 816 * C - 4830 * D + 19121 * E - 59807 * F + 162778 * G - 406135 * H)], ![E + 10 * F + 60 * G + 280 * H, (D + 8 * E + 40 * F + 160 * G + 560 * H) + 17 * (-55 * H), (C + 6 * D + 24 * E + 80 * F + 240 * G + 672 * H) + 17 * (-55 * G + 99 * H), (B + 4 * C + 12 * D + 32 * E + 80 * F + 192 * G + 448 * H) + 17 * (-55 * F + 209 * G - 724 * H), (A + 2 * B + 4 * C + 8 * D + 16 * E + 32 * F + 64 * G + 128 * H) + 17 * (-55 * E + 319 * F - 1142 * G + 3293 * H), 17 * (-55 * D + 429 * E - 1780 * F + 5577 * G - 15135 * H), 17 * (-55 * C + 539 * D - 2638 * E + 9137 * F - 26289 * G + 67879 * H), 17 * (-55 * B + 649 * C - 3716 * D + 14413 * E - 44563 * F + 120457 * G - 299208 * H)], ![F + 12 * G + 84 * H, (E + 10 * F + 60 * G + 280 * H) + 17 * (-26 * H), (D + 8 * E + 40 * F + 160 * G + 560 * H) + 17 * (-26 * G + 23 * H), (C + 6 * D + 24 * E + 80 * F + 240 * G + 672 * H) + 17 * (-26 * F + 75 * G - 317 * H), (B + 4 * C + 12 * D + 32 * E + 80 * F + 192 * G + 448 * H) + 17 * (-26 * E + 127 * F - 467 * G + 1278 * H), (A + 2 * B + 4 * C + 8 * D + 16 * E + 32 * F + 64 * G + 128 * H) + 17 * (-26 * D + 179 * E - 721 * F + 2212 * G - 5963 * H), 17 * (-26 * C + 231 * D - 1079 * E + 3654 * F - 10387 * G + 26621 * H), 17 * (-26 * B + 283 * C - 1541 * D + 5812 * E - 17695 * F + 47395 * G - 117033 * H)], ![G + 14 * H, (F + 12 * G + 84 * H) + 17 * (-7 * H), (E + 10 * F + 60 * G + 280 * H) + 17 * (-7 * G - 5 * H), (D + 8 * E + 40 * F + 160 * G + 560 * H) + 17 * (-7 * F + 9 * G - 89 * H), (C + 6 * D + 24 * E + 80 * F + 240 * G + 672 * H) + 17 * (-7 * E + 23 * F - 107 * G + 222 * H), (B + 4 * C + 12 * D + 32 * E + 80 * F + 192 * G + 448 * H) + 17 * (-7 * D + 37 * E - 153 * F + 436 * G - 1214 * H), (A + 2 * B + 4 * C + 8 * D + 16 * E + 32 * F + 64 * G + 128 * H) + 17 * (-7 * C + 51 * D - 227 * E + 742 * F - 2086 * G + 5279 * H), 17 * (-7 * B + 65 * C - 329 * D + 1196 * E - 3570 * F + 9451 * G - 23163 * H)], ![H, (G + 14 * H) + 17 * (-H), (F + 12 * G + 84 * H) + 17 * (-G - 4 * H), (E + 10 * F + 60 * G + 280 * H) + 17 * (-F - 2 * G - 21 * H), (D + 8 * E + 40 * F + 160 * G + 560 * H) + 17 * (-E - 17 * G - 12 * H), (C + 6 * D + 24 * E + 80 * F + 240 * G + 672 * H) + 17 * (-D + 2 * E - 17 * F + 22 * G - 134 * H), (B + 4 * C + 12 * D + 32 * E + 80 * F + 192 * G + 448 * H) + 17 * (-C + 4 * D - 21 * E + 56 * F - 178 * G + 392 * H), (A + 2 * B + 4 * C + 8 * D + 16 * E + 32 * F + 64 * G + 128 * H) + 17 * (-B + 6 * C - 29 * D + 98 * E - 290 * F + 748 * G - 1833 * H)]])

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE00 : ∀ A B C D E F G H : ℤ, ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM A B C D E F G H) * Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP) 0 0 = (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP * (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp A B C D E F G H)) 0 0 := by
  intro A B C D E F G H
  simp [Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp, Matrix.mul_apply, Fin.sum_univ_eight] <;> ring

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE01 : ∀ A B C D E F G H : ℤ, ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM A B C D E F G H) * Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP) 0 1 = (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP * (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp A B C D E F G H)) 0 1 := by
  intro A B C D E F G H
  simp [Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp, Matrix.mul_apply, Fin.sum_univ_eight] <;> ring

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE02 : ∀ A B C D E F G H : ℤ, ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM A B C D E F G H) * Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP) 0 2 = (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP * (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp A B C D E F G H)) 0 2 := by
  intro A B C D E F G H
  simp [Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp, Matrix.mul_apply, Fin.sum_univ_eight] <;> ring

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE03 : ∀ A B C D E F G H : ℤ, ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM A B C D E F G H) * Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP) 0 3 = (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP * (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp A B C D E F G H)) 0 3 := by
  intro A B C D E F G H
  simp [Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp, Matrix.mul_apply, Fin.sum_univ_eight] <;> ring

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE04 : ∀ A B C D E F G H : ℤ, ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM A B C D E F G H) * Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP) 0 4 = (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP * (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp A B C D E F G H)) 0 4 := by
  intro A B C D E F G H
  simp [Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp, Matrix.mul_apply, Fin.sum_univ_eight] <;> ring

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE05 : ∀ A B C D E F G H : ℤ, ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM A B C D E F G H) * Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP) 0 5 = (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP * (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp A B C D E F G H)) 0 5 := by
  intro A B C D E F G H
  simp [Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp, Matrix.mul_apply, Fin.sum_univ_eight] <;> ring

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE06 : ∀ A B C D E F G H : ℤ, ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM A B C D E F G H) * Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP) 0 6 = (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP * (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp A B C D E F G H)) 0 6 := by
  intro A B C D E F G H
  simp [Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp, Matrix.mul_apply, Fin.sum_univ_eight] <;> ring

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE07 : ∀ A B C D E F G H : ℤ, ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM A B C D E F G H) * Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP) 0 7 = (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP * (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp A B C D E F G H)) 0 7 := by
  intro A B C D E F G H
  simp [Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp, Matrix.mul_apply, Fin.sum_univ_eight] <;> ring

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE10 : ∀ A B C D E F G H : ℤ, ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM A B C D E F G H) * Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP) 1 0 = (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP * (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp A B C D E F G H)) 1 0 := by
  intro A B C D E F G H
  simp [Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp, Matrix.mul_apply, Fin.sum_univ_eight] <;> ring

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE11 : ∀ A B C D E F G H : ℤ, ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM A B C D E F G H) * Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP) 1 1 = (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP * (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp A B C D E F G H)) 1 1 := by
  intro A B C D E F G H
  simp [Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp, Matrix.mul_apply, Fin.sum_univ_eight] <;> ring

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE12 : ∀ A B C D E F G H : ℤ, ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM A B C D E F G H) * Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP) 1 2 = (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP * (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp A B C D E F G H)) 1 2 := by
  intro A B C D E F G H
  simp [Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp, Matrix.mul_apply, Fin.sum_univ_eight] <;> ring

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE13 : ∀ A B C D E F G H : ℤ, ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM A B C D E F G H) * Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP) 1 3 = (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP * (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp A B C D E F G H)) 1 3 := by
  intro A B C D E F G H
  simp [Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp, Matrix.mul_apply, Fin.sum_univ_eight] <;> ring

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE14 : ∀ A B C D E F G H : ℤ, ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM A B C D E F G H) * Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP) 1 4 = (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP * (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp A B C D E F G H)) 1 4 := by
  intro A B C D E F G H
  simp [Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp, Matrix.mul_apply, Fin.sum_univ_eight] <;> ring

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE15 : ∀ A B C D E F G H : ℤ, ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM A B C D E F G H) * Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP) 1 5 = (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP * (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp A B C D E F G H)) 1 5 := by
  intro A B C D E F G H
  simp [Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp, Matrix.mul_apply, Fin.sum_univ_eight] <;> ring

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE16 : ∀ A B C D E F G H : ℤ, ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM A B C D E F G H) * Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP) 1 6 = (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP * (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp A B C D E F G H)) 1 6 := by
  intro A B C D E F G H
  simp [Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp, Matrix.mul_apply, Fin.sum_univ_eight] <;> ring

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE17 : ∀ A B C D E F G H : ℤ, ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM A B C D E F G H) * Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP) 1 7 = (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP * (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp A B C D E F G H)) 1 7 := by
  intro A B C D E F G H
  simp [Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp, Matrix.mul_apply, Fin.sum_univ_eight] <;> ring

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE20 : ∀ A B C D E F G H : ℤ, ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM A B C D E F G H) * Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP) 2 0 = (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP * (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp A B C D E F G H)) 2 0 := by
  intro A B C D E F G H
  simp [Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp, Matrix.mul_apply, Fin.sum_univ_eight] <;> ring

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE21 : ∀ A B C D E F G H : ℤ, ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM A B C D E F G H) * Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP) 2 1 = (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP * (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp A B C D E F G H)) 2 1 := by
  intro A B C D E F G H
  simp [Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp, Matrix.mul_apply, Fin.sum_univ_eight] <;> ring

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE22 : ∀ A B C D E F G H : ℤ, ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM A B C D E F G H) * Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP) 2 2 = (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP * (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp A B C D E F G H)) 2 2 := by
  intro A B C D E F G H
  simp [Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp, Matrix.mul_apply, Fin.sum_univ_eight] <;> ring

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE23 : ∀ A B C D E F G H : ℤ, ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM A B C D E F G H) * Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP) 2 3 = (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP * (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp A B C D E F G H)) 2 3 := by
  intro A B C D E F G H
  simp [Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp, Matrix.mul_apply, Fin.sum_univ_eight] <;> ring

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE24 : ∀ A B C D E F G H : ℤ, ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM A B C D E F G H) * Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP) 2 4 = (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP * (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp A B C D E F G H)) 2 4 := by
  intro A B C D E F G H
  simp [Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp, Matrix.mul_apply, Fin.sum_univ_eight] <;> ring

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE25 : ∀ A B C D E F G H : ℤ, ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM A B C D E F G H) * Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP) 2 5 = (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP * (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp A B C D E F G H)) 2 5 := by
  intro A B C D E F G H
  simp [Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp, Matrix.mul_apply, Fin.sum_univ_eight] <;> ring

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE26 : ∀ A B C D E F G H : ℤ, ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM A B C D E F G H) * Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP) 2 6 = (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP * (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp A B C D E F G H)) 2 6 := by
  intro A B C D E F G H
  simp [Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp, Matrix.mul_apply, Fin.sum_univ_eight] <;> ring

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE27 : ∀ A B C D E F G H : ℤ, ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM A B C D E F G H) * Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP) 2 7 = (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP * (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp A B C D E F G H)) 2 7 := by
  intro A B C D E F G H
  simp [Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp, Matrix.mul_apply, Fin.sum_univ_eight] <;> ring

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE30 : ∀ A B C D E F G H : ℤ, ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM A B C D E F G H) * Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP) 3 0 = (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP * (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp A B C D E F G H)) 3 0 := by
  intro A B C D E F G H
  simp [Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp, Matrix.mul_apply, Fin.sum_univ_eight] <;> ring

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE31 : ∀ A B C D E F G H : ℤ, ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM A B C D E F G H) * Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP) 3 1 = (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP * (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp A B C D E F G H)) 3 1 := by
  intro A B C D E F G H
  simp [Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp, Matrix.mul_apply, Fin.sum_univ_eight] <;> ring

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE32 : ∀ A B C D E F G H : ℤ, ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM A B C D E F G H) * Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP) 3 2 = (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP * (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp A B C D E F G H)) 3 2 := by
  intro A B C D E F G H
  simp [Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp, Matrix.mul_apply, Fin.sum_univ_eight] <;> ring

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE33 : ∀ A B C D E F G H : ℤ, ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM A B C D E F G H) * Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP) 3 3 = (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP * (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp A B C D E F G H)) 3 3 := by
  intro A B C D E F G H
  simp [Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp, Matrix.mul_apply, Fin.sum_univ_eight] <;> ring

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE34 : ∀ A B C D E F G H : ℤ, ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM A B C D E F G H) * Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP) 3 4 = (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP * (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp A B C D E F G H)) 3 4 := by
  intro A B C D E F G H
  simp [Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp, Matrix.mul_apply, Fin.sum_univ_eight] <;> ring

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE35 : ∀ A B C D E F G H : ℤ, ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM A B C D E F G H) * Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP) 3 5 = (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP * (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp A B C D E F G H)) 3 5 := by
  intro A B C D E F G H
  simp [Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp, Matrix.mul_apply, Fin.sum_univ_eight] <;> ring

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE36 : ∀ A B C D E F G H : ℤ, ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM A B C D E F G H) * Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP) 3 6 = (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP * (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp A B C D E F G H)) 3 6 := by
  intro A B C D E F G H
  simp [Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp, Matrix.mul_apply, Fin.sum_univ_eight] <;> ring

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE37 : ∀ A B C D E F G H : ℤ, ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM A B C D E F G H) * Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP) 3 7 = (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP * (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp A B C D E F G H)) 3 7 := by
  intro A B C D E F G H
  simp [Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp, Matrix.mul_apply, Fin.sum_univ_eight] <;> ring

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE40 : ∀ A B C D E F G H : ℤ, ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM A B C D E F G H) * Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP) 4 0 = (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP * (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp A B C D E F G H)) 4 0 := by
  intro A B C D E F G H
  simp [Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp, Matrix.mul_apply, Fin.sum_univ_eight] <;> ring

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE41 : ∀ A B C D E F G H : ℤ, ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM A B C D E F G H) * Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP) 4 1 = (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP * (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp A B C D E F G H)) 4 1 := by
  intro A B C D E F G H
  simp [Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp, Matrix.mul_apply, Fin.sum_univ_eight] <;> ring

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE42 : ∀ A B C D E F G H : ℤ, ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM A B C D E F G H) * Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP) 4 2 = (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP * (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp A B C D E F G H)) 4 2 := by
  intro A B C D E F G H
  simp [Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp, Matrix.mul_apply, Fin.sum_univ_eight] <;> ring

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE43 : ∀ A B C D E F G H : ℤ, ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM A B C D E F G H) * Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP) 4 3 = (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP * (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp A B C D E F G H)) 4 3 := by
  intro A B C D E F G H
  simp [Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp, Matrix.mul_apply, Fin.sum_univ_eight] <;> ring

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE44 : ∀ A B C D E F G H : ℤ, ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM A B C D E F G H) * Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP) 4 4 = (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP * (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp A B C D E F G H)) 4 4 := by
  intro A B C D E F G H
  simp [Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp, Matrix.mul_apply, Fin.sum_univ_eight] <;> ring

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE45 : ∀ A B C D E F G H : ℤ, ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM A B C D E F G H) * Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP) 4 5 = (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP * (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp A B C D E F G H)) 4 5 := by
  intro A B C D E F G H
  simp [Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp, Matrix.mul_apply, Fin.sum_univ_eight] <;> ring

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE46 : ∀ A B C D E F G H : ℤ, ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM A B C D E F G H) * Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP) 4 6 = (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP * (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp A B C D E F G H)) 4 6 := by
  intro A B C D E F G H
  simp [Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp, Matrix.mul_apply, Fin.sum_univ_eight] <;> ring

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE47 : ∀ A B C D E F G H : ℤ, ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM A B C D E F G H) * Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP) 4 7 = (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP * (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp A B C D E F G H)) 4 7 := by
  intro A B C D E F G H
  simp [Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp, Matrix.mul_apply, Fin.sum_univ_eight] <;> ring

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE50 : ∀ A B C D E F G H : ℤ, ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM A B C D E F G H) * Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP) 5 0 = (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP * (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp A B C D E F G H)) 5 0 := by
  intro A B C D E F G H
  simp [Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp, Matrix.mul_apply, Fin.sum_univ_eight] <;> ring

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE51 : ∀ A B C D E F G H : ℤ, ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM A B C D E F G H) * Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP) 5 1 = (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP * (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp A B C D E F G H)) 5 1 := by
  intro A B C D E F G H
  simp [Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp, Matrix.mul_apply, Fin.sum_univ_eight] <;> ring

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE52 : ∀ A B C D E F G H : ℤ, ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM A B C D E F G H) * Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP) 5 2 = (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP * (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp A B C D E F G H)) 5 2 := by
  intro A B C D E F G H
  simp [Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp, Matrix.mul_apply, Fin.sum_univ_eight] <;> ring

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE53 : ∀ A B C D E F G H : ℤ, ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM A B C D E F G H) * Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP) 5 3 = (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP * (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp A B C D E F G H)) 5 3 := by
  intro A B C D E F G H
  simp [Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp, Matrix.mul_apply, Fin.sum_univ_eight] <;> ring

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE54 : ∀ A B C D E F G H : ℤ, ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM A B C D E F G H) * Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP) 5 4 = (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP * (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp A B C D E F G H)) 5 4 := by
  intro A B C D E F G H
  simp [Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp, Matrix.mul_apply, Fin.sum_univ_eight] <;> ring

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE55 : ∀ A B C D E F G H : ℤ, ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM A B C D E F G H) * Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP) 5 5 = (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP * (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp A B C D E F G H)) 5 5 := by
  intro A B C D E F G H
  simp [Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp, Matrix.mul_apply, Fin.sum_univ_eight] <;> ring

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE56 : ∀ A B C D E F G H : ℤ, ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM A B C D E F G H) * Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP) 5 6 = (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP * (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp A B C D E F G H)) 5 6 := by
  intro A B C D E F G H
  simp [Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp, Matrix.mul_apply, Fin.sum_univ_eight] <;> ring

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE57 : ∀ A B C D E F G H : ℤ, ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM A B C D E F G H) * Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP) 5 7 = (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP * (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp A B C D E F G H)) 5 7 := by
  intro A B C D E F G H
  simp [Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp, Matrix.mul_apply, Fin.sum_univ_eight] <;> ring

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE60 : ∀ A B C D E F G H : ℤ, ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM A B C D E F G H) * Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP) 6 0 = (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP * (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp A B C D E F G H)) 6 0 := by
  intro A B C D E F G H
  simp [Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp, Matrix.mul_apply, Fin.sum_univ_eight] <;> ring

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE61 : ∀ A B C D E F G H : ℤ, ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM A B C D E F G H) * Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP) 6 1 = (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP * (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp A B C D E F G H)) 6 1 := by
  intro A B C D E F G H
  simp [Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp, Matrix.mul_apply, Fin.sum_univ_eight] <;> ring

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE62 : ∀ A B C D E F G H : ℤ, ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM A B C D E F G H) * Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP) 6 2 = (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP * (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp A B C D E F G H)) 6 2 := by
  intro A B C D E F G H
  simp [Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp, Matrix.mul_apply, Fin.sum_univ_eight] <;> ring

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE63 : ∀ A B C D E F G H : ℤ, ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM A B C D E F G H) * Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP) 6 3 = (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP * (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp A B C D E F G H)) 6 3 := by
  intro A B C D E F G H
  simp [Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp, Matrix.mul_apply, Fin.sum_univ_eight] <;> ring

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE64 : ∀ A B C D E F G H : ℤ, ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM A B C D E F G H) * Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP) 6 4 = (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP * (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp A B C D E F G H)) 6 4 := by
  intro A B C D E F G H
  simp [Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp, Matrix.mul_apply, Fin.sum_univ_eight] <;> ring

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE65 : ∀ A B C D E F G H : ℤ, ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM A B C D E F G H) * Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP) 6 5 = (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP * (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp A B C D E F G H)) 6 5 := by
  intro A B C D E F G H
  simp [Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp, Matrix.mul_apply, Fin.sum_univ_eight] <;> ring

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE66 : ∀ A B C D E F G H : ℤ, ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM A B C D E F G H) * Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP) 6 6 = (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP * (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp A B C D E F G H)) 6 6 := by
  intro A B C D E F G H
  simp [Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp, Matrix.mul_apply, Fin.sum_univ_eight] <;> ring

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE67 : ∀ A B C D E F G H : ℤ, ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM A B C D E F G H) * Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP) 6 7 = (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP * (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp A B C D E F G H)) 6 7 := by
  intro A B C D E F G H
  simp [Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp, Matrix.mul_apply, Fin.sum_univ_eight] <;> ring

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE70 : ∀ A B C D E F G H : ℤ, ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM A B C D E F G H) * Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP) 7 0 = (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP * (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp A B C D E F G H)) 7 0 := by
  intro A B C D E F G H
  simp [Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp, Matrix.mul_apply, Fin.sum_univ_eight] <;> ring

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE71 : ∀ A B C D E F G H : ℤ, ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM A B C D E F G H) * Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP) 7 1 = (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP * (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp A B C D E F G H)) 7 1 := by
  intro A B C D E F G H
  simp [Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp, Matrix.mul_apply, Fin.sum_univ_eight] <;> ring

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE72 : ∀ A B C D E F G H : ℤ, ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM A B C D E F G H) * Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP) 7 2 = (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP * (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp A B C D E F G H)) 7 2 := by
  intro A B C D E F G H
  simp [Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp, Matrix.mul_apply, Fin.sum_univ_eight] <;> ring

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE73 : ∀ A B C D E F G H : ℤ, ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM A B C D E F G H) * Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP) 7 3 = (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP * (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp A B C D E F G H)) 7 3 := by
  intro A B C D E F G H
  simp [Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp, Matrix.mul_apply, Fin.sum_univ_eight] <;> ring

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE74 : ∀ A B C D E F G H : ℤ, ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM A B C D E F G H) * Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP) 7 4 = (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP * (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp A B C D E F G H)) 7 4 := by
  intro A B C D E F G H
  simp [Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp, Matrix.mul_apply, Fin.sum_univ_eight] <;> ring

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE75 : ∀ A B C D E F G H : ℤ, ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM A B C D E F G H) * Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP) 7 5 = (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP * (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp A B C D E F G H)) 7 5 := by
  intro A B C D E F G H
  simp [Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp, Matrix.mul_apply, Fin.sum_univ_eight] <;> ring

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE76 : ∀ A B C D E F G H : ℤ, ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM A B C D E F G H) * Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP) 7 6 = (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP * (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp A B C D E F G H)) 7 6 := by
  intro A B C D E F G H
  simp [Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp, Matrix.mul_apply, Fin.sum_univ_eight] <;> ring

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE77 : ∀ A B C D E F G H : ℤ, ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM A B C D E F G H) * Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP) 7 7 = (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP * (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp A B C D E F G H)) 7 7 := by
  intro A B C D E F G H
  simp [Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp, Matrix.mul_apply, Fin.sum_univ_eight] <;> ring

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxConj : ∀ A B C D E F G H : ℤ, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM A B C D E F G H * Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP = Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP * Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp A B C D E F G H := by
  intro A B C D E F G H
  ext i j
  fin_cases i <;> fin_cases j
  · exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE00 A B C D E F G H
  · exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE01 A B C D E F G H
  · exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE02 A B C D E F G H
  · exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE03 A B C D E F G H
  · exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE04 A B C D E F G H
  · exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE05 A B C D E F G H
  · exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE06 A B C D E F G H
  · exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE07 A B C D E F G H
  · exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE10 A B C D E F G H
  · exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE11 A B C D E F G H
  · exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE12 A B C D E F G H
  · exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE13 A B C D E F G H
  · exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE14 A B C D E F G H
  · exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE15 A B C D E F G H
  · exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE16 A B C D E F G H
  · exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE17 A B C D E F G H
  · exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE20 A B C D E F G H
  · exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE21 A B C D E F G H
  · exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE22 A B C D E F G H
  · exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE23 A B C D E F G H
  · exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE24 A B C D E F G H
  · exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE25 A B C D E F G H
  · exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE26 A B C D E F G H
  · exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE27 A B C D E F G H
  · exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE30 A B C D E F G H
  · exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE31 A B C D E F G H
  · exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE32 A B C D E F G H
  · exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE33 A B C D E F G H
  · exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE34 A B C D E F G H
  · exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE35 A B C D E F G H
  · exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE36 A B C D E F G H
  · exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE37 A B C D E F G H
  · exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE40 A B C D E F G H
  · exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE41 A B C D E F G H
  · exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE42 A B C D E F G H
  · exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE43 A B C D E F G H
  · exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE44 A B C D E F G H
  · exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE45 A B C D E F G H
  · exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE46 A B C D E F G H
  · exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE47 A B C D E F G H
  · exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE50 A B C D E F G H
  · exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE51 A B C D E F G H
  · exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE52 A B C D E F G H
  · exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE53 A B C D E F G H
  · exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE54 A B C D E F G H
  · exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE55 A B C D E F G H
  · exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE56 A B C D E F G H
  · exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE57 A B C D E F G H
  · exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE60 A B C D E F G H
  · exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE61 A B C D E F G H
  · exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE62 A B C D E F G H
  · exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE63 A B C D E F G H
  · exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE64 A B C D E F G H
  · exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE65 A B C D E F G H
  · exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE66 A B C D E F G H
  · exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE67 A B C D E F G H
  · exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE70 A B C D E F G H
  · exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE71 A B C D E F G H
  · exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE72 A B C D E F G H
  · exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE73 A B C D E F G H
  · exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE74 A B C D E F G H
  · exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE75 A B C D E F G H
  · exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE76 A B C D E F G H
  · exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxE77 A B C D E F G H

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxU01 : ∀ A B C D E F G H : ℤ, ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp A B C D E F G H).map (Int.castRingHom (ZMod 17))) 0 1 = 0 := by
  intro A B C D E F G H
  simp [Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp, Matrix.map_apply]
  push_cast
  rw [show (17 : ZMod 17) = 0 by decide]
  simp

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxU02 : ∀ A B C D E F G H : ℤ, ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp A B C D E F G H).map (Int.castRingHom (ZMod 17))) 0 2 = 0 := by
  intro A B C D E F G H
  simp [Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp, Matrix.map_apply]
  push_cast
  rw [show (17 : ZMod 17) = 0 by decide]
  simp

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxU03 : ∀ A B C D E F G H : ℤ, ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp A B C D E F G H).map (Int.castRingHom (ZMod 17))) 0 3 = 0 := by
  intro A B C D E F G H
  simp [Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp, Matrix.map_apply]
  push_cast
  rw [show (17 : ZMod 17) = 0 by decide]
  simp

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxU04 : ∀ A B C D E F G H : ℤ, ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp A B C D E F G H).map (Int.castRingHom (ZMod 17))) 0 4 = 0 := by
  intro A B C D E F G H
  simp [Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp, Matrix.map_apply]
  push_cast
  rw [show (17 : ZMod 17) = 0 by decide]
  simp

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxU05 : ∀ A B C D E F G H : ℤ, ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp A B C D E F G H).map (Int.castRingHom (ZMod 17))) 0 5 = 0 := by
  intro A B C D E F G H
  simp [Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp, Matrix.map_apply]
  push_cast
  rw [show (17 : ZMod 17) = 0 by decide]
  simp

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxU06 : ∀ A B C D E F G H : ℤ, ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp A B C D E F G H).map (Int.castRingHom (ZMod 17))) 0 6 = 0 := by
  intro A B C D E F G H
  simp [Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp, Matrix.map_apply]
  push_cast
  rw [show (17 : ZMod 17) = 0 by decide]
  simp

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxU07 : ∀ A B C D E F G H : ℤ, ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp A B C D E F G H).map (Int.castRingHom (ZMod 17))) 0 7 = 0 := by
  intro A B C D E F G H
  simp [Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp, Matrix.map_apply]
  push_cast
  rw [show (17 : ZMod 17) = 0 by decide]
  simp

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxU12 : ∀ A B C D E F G H : ℤ, ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp A B C D E F G H).map (Int.castRingHom (ZMod 17))) 1 2 = 0 := by
  intro A B C D E F G H
  simp [Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp, Matrix.map_apply]
  push_cast
  rw [show (17 : ZMod 17) = 0 by decide]
  simp

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxU13 : ∀ A B C D E F G H : ℤ, ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp A B C D E F G H).map (Int.castRingHom (ZMod 17))) 1 3 = 0 := by
  intro A B C D E F G H
  simp [Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp, Matrix.map_apply]
  push_cast
  rw [show (17 : ZMod 17) = 0 by decide]
  simp

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxU14 : ∀ A B C D E F G H : ℤ, ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp A B C D E F G H).map (Int.castRingHom (ZMod 17))) 1 4 = 0 := by
  intro A B C D E F G H
  simp [Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp, Matrix.map_apply]
  push_cast
  rw [show (17 : ZMod 17) = 0 by decide]
  simp

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxU15 : ∀ A B C D E F G H : ℤ, ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp A B C D E F G H).map (Int.castRingHom (ZMod 17))) 1 5 = 0 := by
  intro A B C D E F G H
  simp [Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp, Matrix.map_apply]
  push_cast
  rw [show (17 : ZMod 17) = 0 by decide]
  simp

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxU16 : ∀ A B C D E F G H : ℤ, ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp A B C D E F G H).map (Int.castRingHom (ZMod 17))) 1 6 = 0 := by
  intro A B C D E F G H
  simp [Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp, Matrix.map_apply]
  push_cast
  rw [show (17 : ZMod 17) = 0 by decide]
  simp

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxU17 : ∀ A B C D E F G H : ℤ, ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp A B C D E F G H).map (Int.castRingHom (ZMod 17))) 1 7 = 0 := by
  intro A B C D E F G H
  simp [Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp, Matrix.map_apply]
  push_cast
  rw [show (17 : ZMod 17) = 0 by decide]
  simp

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxU23 : ∀ A B C D E F G H : ℤ, ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp A B C D E F G H).map (Int.castRingHom (ZMod 17))) 2 3 = 0 := by
  intro A B C D E F G H
  simp [Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp, Matrix.map_apply]
  push_cast
  rw [show (17 : ZMod 17) = 0 by decide]
  simp

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxU24 : ∀ A B C D E F G H : ℤ, ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp A B C D E F G H).map (Int.castRingHom (ZMod 17))) 2 4 = 0 := by
  intro A B C D E F G H
  simp [Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp, Matrix.map_apply]
  push_cast
  rw [show (17 : ZMod 17) = 0 by decide]
  simp

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxU25 : ∀ A B C D E F G H : ℤ, ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp A B C D E F G H).map (Int.castRingHom (ZMod 17))) 2 5 = 0 := by
  intro A B C D E F G H
  simp [Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp, Matrix.map_apply]
  push_cast
  rw [show (17 : ZMod 17) = 0 by decide]
  simp

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxU26 : ∀ A B C D E F G H : ℤ, ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp A B C D E F G H).map (Int.castRingHom (ZMod 17))) 2 6 = 0 := by
  intro A B C D E F G H
  simp [Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp, Matrix.map_apply]
  push_cast
  rw [show (17 : ZMod 17) = 0 by decide]
  simp

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxU27 : ∀ A B C D E F G H : ℤ, ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp A B C D E F G H).map (Int.castRingHom (ZMod 17))) 2 7 = 0 := by
  intro A B C D E F G H
  simp [Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp, Matrix.map_apply]
  push_cast
  rw [show (17 : ZMod 17) = 0 by decide]
  simp

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxU34 : ∀ A B C D E F G H : ℤ, ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp A B C D E F G H).map (Int.castRingHom (ZMod 17))) 3 4 = 0 := by
  intro A B C D E F G H
  simp [Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp, Matrix.map_apply]
  push_cast
  rw [show (17 : ZMod 17) = 0 by decide]
  simp

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxU35 : ∀ A B C D E F G H : ℤ, ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp A B C D E F G H).map (Int.castRingHom (ZMod 17))) 3 5 = 0 := by
  intro A B C D E F G H
  simp [Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp, Matrix.map_apply]
  push_cast
  rw [show (17 : ZMod 17) = 0 by decide]
  simp

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxU36 : ∀ A B C D E F G H : ℤ, ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp A B C D E F G H).map (Int.castRingHom (ZMod 17))) 3 6 = 0 := by
  intro A B C D E F G H
  simp [Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp, Matrix.map_apply]
  push_cast
  rw [show (17 : ZMod 17) = 0 by decide]
  simp

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxU37 : ∀ A B C D E F G H : ℤ, ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp A B C D E F G H).map (Int.castRingHom (ZMod 17))) 3 7 = 0 := by
  intro A B C D E F G H
  simp [Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp, Matrix.map_apply]
  push_cast
  rw [show (17 : ZMod 17) = 0 by decide]
  simp

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxU45 : ∀ A B C D E F G H : ℤ, ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp A B C D E F G H).map (Int.castRingHom (ZMod 17))) 4 5 = 0 := by
  intro A B C D E F G H
  simp [Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp, Matrix.map_apply]
  push_cast
  rw [show (17 : ZMod 17) = 0 by decide]
  simp

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxU46 : ∀ A B C D E F G H : ℤ, ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp A B C D E F G H).map (Int.castRingHom (ZMod 17))) 4 6 = 0 := by
  intro A B C D E F G H
  simp [Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp, Matrix.map_apply]
  push_cast
  rw [show (17 : ZMod 17) = 0 by decide]
  simp

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxU47 : ∀ A B C D E F G H : ℤ, ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp A B C D E F G H).map (Int.castRingHom (ZMod 17))) 4 7 = 0 := by
  intro A B C D E F G H
  simp [Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp, Matrix.map_apply]
  push_cast
  rw [show (17 : ZMod 17) = 0 by decide]
  simp

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxU56 : ∀ A B C D E F G H : ℤ, ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp A B C D E F G H).map (Int.castRingHom (ZMod 17))) 5 6 = 0 := by
  intro A B C D E F G H
  simp [Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp, Matrix.map_apply]
  push_cast
  rw [show (17 : ZMod 17) = 0 by decide]
  simp

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxU57 : ∀ A B C D E F G H : ℤ, ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp A B C D E F G H).map (Int.castRingHom (ZMod 17))) 5 7 = 0 := by
  intro A B C D E F G H
  simp [Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp, Matrix.map_apply]
  push_cast
  rw [show (17 : ZMod 17) = 0 by decide]
  simp

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxU67 : ∀ A B C D E F G H : ℤ, ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp A B C D E F G H).map (Int.castRingHom (ZMod 17))) 6 7 = 0 := by
  intro A B C D E F G H
  simp [Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp, Matrix.map_apply]
  push_cast
  rw [show (17 : ZMod 17) = 0 by decide]
  simp

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxV10 : Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP 1 0 = 0 := rfl

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxV20 : Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP 2 0 = 0 := rfl

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxV21 : Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP 2 1 = 0 := rfl

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxV30 : Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP 3 0 = 0 := rfl

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxV31 : Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP 3 1 = 0 := rfl

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxV32 : Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP 3 2 = 0 := rfl

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxV40 : Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP 4 0 = 0 := rfl

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxV41 : Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP 4 1 = 0 := rfl

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxV42 : Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP 4 2 = 0 := rfl

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxV43 : Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP 4 3 = 0 := rfl

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxV50 : Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP 5 0 = 0 := rfl

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxV51 : Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP 5 1 = 0 := rfl

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxV52 : Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP 5 2 = 0 := rfl

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxV53 : Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP 5 3 = 0 := rfl

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxV54 : Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP 5 4 = 0 := rfl

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxV60 : Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP 6 0 = 0 := rfl

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxV61 : Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP 6 1 = 0 := rfl

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxV62 : Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP 6 2 = 0 := rfl

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxV63 : Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP 6 3 = 0 := rfl

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxV64 : Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP 6 4 = 0 := rfl

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxV65 : Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP 6 5 = 0 := rfl

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxV70 : Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP 7 0 = 0 := rfl

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxV71 : Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP 7 1 = 0 := rfl

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxV72 : Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP 7 2 = 0 := rfl

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxV73 : Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP 7 3 = 0 := rfl

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxV74 : Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP 7 4 = 0 := rfl

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxV75 : Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP 7 5 = 0 := rfl

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxV76 : Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP 7 6 = 0 := rfl

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxW0 : ∀ j : Fin 8, j < 0 → ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP).map (Int.castRingHom (ZMod 17))) 0 j = 0 := by
  intro j hj
  fin_cases j
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxW1 : ∀ j : Fin 8, j < 1 → ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP).map (Int.castRingHom (ZMod 17))) 1 j = 0 := by
  intro j hj
  fin_cases j
  · exact (congrArg (Int.castRingHom (ZMod 17)) Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxV10).trans (map_zero (Int.castRingHom (ZMod 17)))
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxW2 : ∀ j : Fin 8, j < 2 → ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP).map (Int.castRingHom (ZMod 17))) 2 j = 0 := by
  intro j hj
  fin_cases j
  · exact (congrArg (Int.castRingHom (ZMod 17)) Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxV20).trans (map_zero (Int.castRingHom (ZMod 17)))
  · exact (congrArg (Int.castRingHom (ZMod 17)) Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxV21).trans (map_zero (Int.castRingHom (ZMod 17)))
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxW3 : ∀ j : Fin 8, j < 3 → ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP).map (Int.castRingHom (ZMod 17))) 3 j = 0 := by
  intro j hj
  fin_cases j
  · exact (congrArg (Int.castRingHom (ZMod 17)) Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxV30).trans (map_zero (Int.castRingHom (ZMod 17)))
  · exact (congrArg (Int.castRingHom (ZMod 17)) Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxV31).trans (map_zero (Int.castRingHom (ZMod 17)))
  · exact (congrArg (Int.castRingHom (ZMod 17)) Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxV32).trans (map_zero (Int.castRingHom (ZMod 17)))
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxW4 : ∀ j : Fin 8, j < 4 → ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP).map (Int.castRingHom (ZMod 17))) 4 j = 0 := by
  intro j hj
  fin_cases j
  · exact (congrArg (Int.castRingHom (ZMod 17)) Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxV40).trans (map_zero (Int.castRingHom (ZMod 17)))
  · exact (congrArg (Int.castRingHom (ZMod 17)) Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxV41).trans (map_zero (Int.castRingHom (ZMod 17)))
  · exact (congrArg (Int.castRingHom (ZMod 17)) Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxV42).trans (map_zero (Int.castRingHom (ZMod 17)))
  · exact (congrArg (Int.castRingHom (ZMod 17)) Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxV43).trans (map_zero (Int.castRingHom (ZMod 17)))
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxW5 : ∀ j : Fin 8, j < 5 → ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP).map (Int.castRingHom (ZMod 17))) 5 j = 0 := by
  intro j hj
  fin_cases j
  · exact (congrArg (Int.castRingHom (ZMod 17)) Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxV50).trans (map_zero (Int.castRingHom (ZMod 17)))
  · exact (congrArg (Int.castRingHom (ZMod 17)) Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxV51).trans (map_zero (Int.castRingHom (ZMod 17)))
  · exact (congrArg (Int.castRingHom (ZMod 17)) Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxV52).trans (map_zero (Int.castRingHom (ZMod 17)))
  · exact (congrArg (Int.castRingHom (ZMod 17)) Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxV53).trans (map_zero (Int.castRingHom (ZMod 17)))
  · exact (congrArg (Int.castRingHom (ZMod 17)) Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxV54).trans (map_zero (Int.castRingHom (ZMod 17)))
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxW6 : ∀ j : Fin 8, j < 6 → ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP).map (Int.castRingHom (ZMod 17))) 6 j = 0 := by
  intro j hj
  fin_cases j
  · exact (congrArg (Int.castRingHom (ZMod 17)) Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxV60).trans (map_zero (Int.castRingHom (ZMod 17)))
  · exact (congrArg (Int.castRingHom (ZMod 17)) Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxV61).trans (map_zero (Int.castRingHom (ZMod 17)))
  · exact (congrArg (Int.castRingHom (ZMod 17)) Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxV62).trans (map_zero (Int.castRingHom (ZMod 17)))
  · exact (congrArg (Int.castRingHom (ZMod 17)) Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxV63).trans (map_zero (Int.castRingHom (ZMod 17)))
  · exact (congrArg (Int.castRingHom (ZMod 17)) Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxV64).trans (map_zero (Int.castRingHom (ZMod 17)))
  · exact (congrArg (Int.castRingHom (ZMod 17)) Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxV65).trans (map_zero (Int.castRingHom (ZMod 17)))
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxW7 : ∀ j : Fin 8, j < 7 → ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP).map (Int.castRingHom (ZMod 17))) 7 j = 0 := by
  intro j hj
  fin_cases j
  · exact (congrArg (Int.castRingHom (ZMod 17)) Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxV70).trans (map_zero (Int.castRingHom (ZMod 17)))
  · exact (congrArg (Int.castRingHom (ZMod 17)) Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxV71).trans (map_zero (Int.castRingHom (ZMod 17)))
  · exact (congrArg (Int.castRingHom (ZMod 17)) Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxV72).trans (map_zero (Int.castRingHom (ZMod 17)))
  · exact (congrArg (Int.castRingHom (ZMod 17)) Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxV73).trans (map_zero (Int.castRingHom (ZMod 17)))
  · exact (congrArg (Int.castRingHom (ZMod 17)) Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxV74).trans (map_zero (Int.castRingHom (ZMod 17)))
  · exact (congrArg (Int.castRingHom (ZMod 17)) Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxV75).trans (map_zero (Int.castRingHom (ZMod 17)))
  · exact (congrArg (Int.castRingHom (ZMod 17)) Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxV76).trans (map_zero (Int.castRingHom (ZMod 17)))
  · exact absurd hj (by decide)

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxPdet : ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP).map (Int.castRingHom (ZMod 17))).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (M := (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP).map (Int.castRingHom (ZMod 17))) (by intro i j hij; fin_cases i <;> first | exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxW0 j hij | exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxW1 j hij | exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxW2 j hij | exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxW3 j hij | exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxW4 j hij | exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxW5 j hij | exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxW6 j hij | exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxW7 j hij)]
  simp [Fin.prod_univ_eight, Matrix.map_apply, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP]

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxX0 : ∀ A B C D E F G H : ℤ, ∀ j : Fin 8, 0 < j → ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp A B C D E F G H).map (Int.castRingHom (ZMod 17))) 0 j = 0 := by
  intro A B C D E F G H j hj
  fin_cases j
  · exact absurd hj (by decide)
  · exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxU01 A B C D E F G H
  · exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxU02 A B C D E F G H
  · exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxU03 A B C D E F G H
  · exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxU04 A B C D E F G H
  · exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxU05 A B C D E F G H
  · exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxU06 A B C D E F G H
  · exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxU07 A B C D E F G H

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxX1 : ∀ A B C D E F G H : ℤ, ∀ j : Fin 8, 1 < j → ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp A B C D E F G H).map (Int.castRingHom (ZMod 17))) 1 j = 0 := by
  intro A B C D E F G H j hj
  fin_cases j
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxU12 A B C D E F G H
  · exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxU13 A B C D E F G H
  · exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxU14 A B C D E F G H
  · exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxU15 A B C D E F G H
  · exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxU16 A B C D E F G H
  · exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxU17 A B C D E F G H

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxX2 : ∀ A B C D E F G H : ℤ, ∀ j : Fin 8, 2 < j → ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp A B C D E F G H).map (Int.castRingHom (ZMod 17))) 2 j = 0 := by
  intro A B C D E F G H j hj
  fin_cases j
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxU23 A B C D E F G H
  · exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxU24 A B C D E F G H
  · exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxU25 A B C D E F G H
  · exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxU26 A B C D E F G H
  · exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxU27 A B C D E F G H

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxX3 : ∀ A B C D E F G H : ℤ, ∀ j : Fin 8, 3 < j → ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp A B C D E F G H).map (Int.castRingHom (ZMod 17))) 3 j = 0 := by
  intro A B C D E F G H j hj
  fin_cases j
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxU34 A B C D E F G H
  · exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxU35 A B C D E F G H
  · exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxU36 A B C D E F G H
  · exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxU37 A B C D E F G H

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxX4 : ∀ A B C D E F G H : ℤ, ∀ j : Fin 8, 4 < j → ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp A B C D E F G H).map (Int.castRingHom (ZMod 17))) 4 j = 0 := by
  intro A B C D E F G H j hj
  fin_cases j
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxU45 A B C D E F G H
  · exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxU46 A B C D E F G H
  · exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxU47 A B C D E F G H

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxX5 : ∀ A B C D E F G H : ℤ, ∀ j : Fin 8, 5 < j → ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp A B C D E F G H).map (Int.castRingHom (ZMod 17))) 5 j = 0 := by
  intro A B C D E F G H j hj
  fin_cases j
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxU56 A B C D E F G H
  · exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxU57 A B C D E F G H

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxX6 : ∀ A B C D E F G H : ℤ, ∀ j : Fin 8, 6 < j → ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp A B C D E F G H).map (Int.castRingHom (ZMod 17))) 6 j = 0 := by
  intro A B C D E F G H j hj
  fin_cases j
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxU67 A B C D E F G H

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxX7 : ∀ A B C D E F G H : ℤ, ∀ j : Fin 8, 7 < j → ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp A B C D E F G H).map (Int.castRingHom (ZMod 17))) 7 j = 0 := by
  intro A B C D E F G H j hj
  fin_cases j
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTdet : ∀ A B C D E F G H : ℤ, ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp A B C D E F G H).map (Int.castRingHom (ZMod 17))).det = ((A + 2 * B + 4 * C + 8 * D + 16 * E + 32 * F + 64 * G + 128 * H : ℤ) : ZMod 17) ^ 8 := by
  intro A B C D E F G H
  rw [Matrix.det_of_isLowerTriangular _ (by intro i j hij; fin_cases i <;> first | exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxX0 A B C D E F G H j hij | exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxX1 A B C D E F G H j hij | exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxX2 A B C D E F G H j hij | exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxX3 A B C D E F G H j hij | exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxX4 A B C D E F G H j hij | exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxX5 A B C D E F G H j hij | exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxX6 A B C D E F G H j hij | exact Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxX7 A B C D E F G H j hij)]
  simp [Fin.prod_univ_eight, Matrix.map_apply, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp]
  push_cast
  rw [show (17 : ZMod 17) = 0 by decide]
  simp [pow_succ]

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxDet : ∀ A B C D E F G H : ℤ, ((Matrix.det (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM A B C D E F G H) : ℤ) : ZMod 17) = ((A + 2 * B + 4 * C + 8 * D + 16 * E + 32 * F + 64 * G + 128 * H : ℤ) : ZMod 17) ^ 8 := by
  intro A B C D E F G H
  have hMP : (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM A B C D E F G H).map (Int.castRingHom (ZMod 17)) * (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP).map (Int.castRingHom (ZMod 17)) = (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxP).map (Int.castRingHom (ZMod 17)) * (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTp A B C D E F G H).map (Int.castRingHom (ZMod 17)) := by
    have h := congrArg (fun X : Matrix (Fin 8) (Fin 8) ℤ => X.map (Int.castRingHom (ZMod 17))) (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxConj A B C D E F G H)
    rw [Matrix.map_mul, Matrix.map_mul] at h
    exact h
  have hcast : ((Matrix.det (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM A B C D E F G H) : ℤ) : ZMod 17) = ((Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM A B C D E F G H).map (Int.castRingHom (ZMod 17))).det :=
    Int.cast_det _
  have hdet := congrArg Matrix.det hMP
  rw [Matrix.det_mul, Matrix.det_mul, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxPdet, Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxTdet A B C D E F G H] at hdet
  rw [hcast]
  simpa using hdet

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieve : ∀ A B C D E F G H S N : ℤ, (S = 1 ∨ S = (-1)) → N = Matrix.det (Matrix.of ![![A, -H, -G + H, -F + G - 8 * H, -E + F - 8 * G + 9 * H, -D + E - 8 * F + 9 * G - 44 * H, -C + D - 8 * E + 9 * F - 44 * G + 54 * H, -B + C - 8 * D + 9 * E - 44 * F + 54 * G - 208 * H], ![B, A + 4 * H, 4 * G - 5 * H, 4 * F - 5 * G + 33 * H, 4 * E - 5 * F + 33 * G - 44 * H, 4 * D - 5 * E + 33 * F - 44 * G + 185 * H, 4 * C - 5 * D + 33 * E - 44 * F + 185 * G - 260 * H, 4 * B - 5 * C + 33 * D - 44 * E + 185 * F - 260 * G + 886 * H], ![C, B + 10 * H, A + 10 * G - 6 * H, 10 * F - 6 * G + 75 * H, 10 * E - 6 * F + 75 * G - 57 * H, 10 * D - 6 * E + 75 * F - 57 * G + 396 * H, 10 * C - 6 * D + 75 * E - 57 * F + 396 * G - 355 * H, 10 * B - 6 * C + 75 * D - 57 * E + 396 * F - 355 * G + 1820 * H], ![D, C - 10 * H, B - 10 * G + 20 * H, A - 10 * F + 20 * G - 86 * H, -10 * E + 20 * F - 86 * G + 165 * H, -10 * D + 20 * E - 86 * F + 165 * G - 497 * H, -10 * C + 20 * D - 86 * E + 165 * F - 497 * G + 936 * H, -10 * B + 20 * C - 86 * D + 165 * E - 497 * F + 936 * G - 2435 * H], ![E, D - 15 * H, C - 15 * G + 5 * H, B - 15 * F + 5 * G - 100 * H, A - 15 * E + 5 * F - 100 * G + 49 * H, -15 * D + 5 * E - 100 * F + 49 * G - 495 * H, -15 * C + 5 * D - 100 * E + 49 * F - 495 * G + 313 * H, -15 * B + 5 * C - 100 * D + 49 * E - 495 * F + 313 * G - 2184 * H], ![F, E + 6 * H, D + 6 * G - 21 * H, C + 6 * F - 21 * G + 53 * H, B + 6 * E - 21 * F + 53 * G - 154 * H, A + 6 * D - 21 * E + 53 * F - 154 * G + 313 * H, 6 * C - 21 * D + 53 * E - 154 * F + 313 * G - 819 * H, 6 * B - 21 * C + 53 * D - 154 * E + 313 * F - 819 * G + 1561 * H], ![G, F + 7 * H, E + 7 * G - H, D + 7 * F - G + 35 * H, C + 7 * E - F + 35 * G - 10 * H, B + 7 * D - E + 35 * F - 10 * G + 154 * H, A + 7 * C - D + 35 * E - 10 * F + 154 * G - 65 * H, 7 * B - C + 35 * D - 10 * E + 154 * F - 65 * G + 637 * H], ![H, G - H, F - G + 8 * H, E - F + 8 * G - 9 * H, D - E + 8 * F - 9 * G + 44 * H, C - D + 8 * E - 9 * F + 44 * G - 54 * H, B - C + 8 * D - 9 * E + 44 * F - 54 * G + 208 * H, A - B + 8 * C - 9 * D + 44 * E - 54 * F + 208 * G - 273 * H]]) → (N = 1 ∨ N = (-1) ∨ N = 2 ∨ N = (-2) ∨ N = 5 ∨ N = (-5)) → (∃ K : ℤ, A + 2 * B + 4 * C + 8 * D + 16 * E + 32 * F + 64 * G + 128 * H = S + 17 * K) → N = 1 := by
  intro A B C D E F G H S N hS hN hvals hcong
  obtain ⟨K, hK⟩ := hcong
  have hmod : ((N : ℤ) : ZMod 17) = 1 := by
    rw [hN]
    change ((Matrix.det (Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxM A B C D E F G H) : ℤ) : ZMod 17) = 1
    rw [Conjectures.ArxivProblems.CayleyFourSalemPhiSeventeenTraceNormSieveAuxDet A B C D E F G H]
    have hu : ((A + 2 * B + 4 * C + 8 * D + 16 * E + 32 * F + 64 * G + 128 * H : ℤ) : ZMod 17) = (S : ZMod 17) := by
      rw [hK]
      push_cast
      rw [show (17 : ZMod 17) = 0 by decide]
      simp
    rw [hu]
    rcases hS with rfl | rfl <;> decide
  have hdvd : (17 : ℤ) ∣ N - 1 := by
    have hmeq := (ZMod.intCast_eq_intCast_iff N 1 17).mp (by simpa using hmod)
    have hd := (Int.modEq_iff_dvd).mp hmeq
    exact dvd_neg.mp (by simpa using hd)
  obtain ⟨M, hM⟩ := hdvd
  rcases hvals with h | h | h | h | h | h <;> omega
