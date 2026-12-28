import Mathlib

def R75Phi19M : ∀ A B C D E F G H I : ℤ, Matrix (Fin 9) (Fin 9) ℤ := fun A B C D E F G H I => (Matrix.of ![![A, -I, -H + I, -G + H - 9 * I, -F + G - 9 * H + 10 * I, -E + F - 9 * G + 10 * H - 54 * I, -D + E - 9 * F + 10 * G - 54 * H + 65 * I, -C + D - 9 * E + 10 * F - 54 * G + 65 * H - 273 * I, -B + C - 9 * D + 10 * E - 54 * F + 65 * G - 273 * H + 350 * I], ![B, A - 5 * I, -5 * H + 4 * I, -5 * G + 4 * H - 44 * I, -5 * F + 4 * G - 44 * H + 41 * I, -5 * E + 4 * F - 44 * G + 41 * H - 260 * I, -5 * D + 4 * E - 44 * F + 41 * G - 260 * H + 271 * I, -5 * C + 4 * D - 44 * E + 41 * F - 260 * G + 271 * H - 1300 * I, -5 * B + 4 * C - 44 * D + 41 * E - 260 * F + 271 * G - 1300 * H + 1477 * I], ![C, B + 10 * I, A + 10 * H - 15 * I, 10 * G - 15 * H + 94 * I, 10 * F - 15 * G + 94 * H - 144 * I, 10 * E - 15 * F + 94 * G - 144 * H + 581 * I, 10 * D - 15 * E + 94 * F - 144 * G + 581 * H - 910 * I, 10 * C - 15 * D + 94 * E - 144 * F + 581 * G - 910 * H + 3001 * I, 10 * B - 15 * C + 94 * D - 144 * E + 581 * F - 910 * G + 3001 * H - 4800 * I], ![D, C + 20 * I, B + 20 * H - 10 * I, A + 20 * G - 10 * H + 165 * I, 20 * F - 10 * G + 165 * H - 106 * I, 20 * E - 10 * F + 165 * G - 106 * H + 936 * I, 20 * D - 10 * E + 165 * F - 106 * G + 936 * H - 719 * I, 20 * C - 10 * D + 165 * E - 106 * F + 936 * G - 719 * H + 4550 * I, 20 * B - 10 * C + 165 * D - 106 * E + 936 * F - 719 * G + 4550 * H - 3999 * I], ![E, D - 15 * I, C - 15 * H + 35 * I, B - 15 * G + 35 * H - 145 * I, A - 15 * F + 35 * G - 145 * H + 315 * I, -15 * E + 35 * F - 145 * G + 315 * H - 916 * I, -15 * D + 35 * E - 145 * F + 315 * G - 916 * H + 1911 * I, -15 * C + 35 * D - 145 * E + 315 * F - 916 * G + 1911 * H - 4814 * I, -15 * B + 35 * C - 145 * D + 315 * E - 916 * F + 1911 * G - 4814 * H + 9800 * I], ![F, E - 21 * I, D - 21 * H + 6 * I, C - 21 * G + 6 * H - 154 * I, B - 21 * F + 6 * G - 154 * H + 65 * I, A - 21 * E + 6 * F - 154 * G + 65 * H - 819 * I, -21 * D + 6 * E - 154 * F + 65 * G - 819 * H + 449 * I, -21 * C + 6 * D - 154 * E + 65 * F - 819 * G + 449 * H - 3822 * I, -21 * B + 6 * C - 154 * D + 65 * E - 819 * F + 449 * G - 3822 * H + 2536 * I], ![G, F + 7 * I, E + 7 * H - 28 * I, D + 7 * G - 28 * H + 69 * I, C + 7 * F - 28 * G + 69 * H - 224 * I, B + 7 * E - 28 * F + 69 * G - 224 * H + 443 * I, A + 7 * D - 28 * E + 69 * F - 224 * G + 443 * H - 1274 * I, 7 * C - 28 * D + 69 * E - 224 * F + 443 * G - 1274 * H + 2360 * I, 7 * B - 28 * C + 69 * D - 224 * E + 443 * F - 1274 * G + 2360 * H - 6272 * I], ![H, G + 8 * I, F + 8 * H - I, E + 8 * G - H + 44 * I, D + 8 * F - G + 44 * H - 11 * I, C + 8 * E - F + 44 * G - 11 * H + 208 * I, B + 8 * D - E + 44 * F - 11 * G + 208 * H - 77 * I, A + 8 * C - D + 44 * E - 11 * F + 208 * G - 77 * H + 910 * I, 8 * B - C + 44 * D - 11 * E + 208 * F - 77 * G + 910 * H - 440 * I], ![I, H - I, G - H + 9 * I, F - G + 9 * H - 10 * I, E - F + 9 * G - 10 * H + 54 * I, D - E + 9 * F - 10 * G + 54 * H - 65 * I, C - D + 9 * E - 10 * F + 54 * G - 65 * H + 273 * I, B - C + 9 * D - 10 * E + 54 * F - 65 * G + 273 * H - 350 * I, A - B + 9 * C - 10 * D + 54 * E - 65 * F + 273 * G - 350 * H + 1260 * I]])

def R75Phi19P : Matrix (Fin 9) (Fin 9) ℤ := (Matrix.of ![![1, -2, 4, -8, 16, -32, 64, -128, 256], ![0, 1, -4, 12, -32, 80, -192, 448, -1024], ![0, 0, 1, -6, 24, -80, 240, -672, 1792], ![0, 0, 0, 1, -8, 40, -160, 560, -1792], ![0, 0, 0, 0, 1, -10, 60, -280, 1120], ![0, 0, 0, 0, 0, 1, -12, 84, -448], ![0, 0, 0, 0, 0, 0, 1, -14, 112], ![0, 0, 0, 0, 0, 0, 0, 1, -16], ![0, 0, 0, 0, 0, 0, 0, 0, 1]])

def R75Phi19T : ∀ A B C D E F G H I : ℤ, Matrix (Fin 9) (Fin 9) ℤ := fun A B C D E F G H I => (Matrix.of ![![A + 2 * B + 4 * C + 8 * D + 16 * E + 32 * F + 64 * G + 128 * H + 256 * I, 0, 0, 0, 0, 0, 0, 0, 0], ![B + 4 * C + 12 * D + 32 * E + 80 * F + 192 * G + 448 * H + 1024 * I, A + 2 * B + 4 * C + 8 * D + 16 * E + 32 * F + 64 * G + 128 * H + 256 * I, 0, 0, 0, 0, 0, 0, 0], ![C + 6 * D + 24 * E + 80 * F + 240 * G + 672 * H + 1792 * I, B + 4 * C + 12 * D + 32 * E + 80 * F + 192 * G + 448 * H + 1024 * I, A + 2 * B + 4 * C + 8 * D + 16 * E + 32 * F + 64 * G + 128 * H + 256 * I, 0, 0, 0, 0, 0, 0], ![D + 8 * E + 40 * F + 160 * G + 560 * H + 1792 * I, C + 6 * D + 24 * E + 80 * F + 240 * G + 672 * H + 1792 * I, B + 4 * C + 12 * D + 32 * E + 80 * F + 192 * G + 448 * H + 1024 * I, A + 2 * B + 4 * C + 8 * D + 16 * E + 32 * F + 64 * G + 128 * H + 256 * I, 0, 0, 0, 0, 0], ![E + 10 * F + 60 * G + 280 * H + 1120 * I, D + 8 * E + 40 * F + 160 * G + 560 * H + 1792 * I, C + 6 * D + 24 * E + 80 * F + 240 * G + 672 * H + 1792 * I, B + 4 * C + 12 * D + 32 * E + 80 * F + 192 * G + 448 * H + 1024 * I, A + 2 * B + 4 * C + 8 * D + 16 * E + 32 * F + 64 * G + 128 * H + 256 * I, 0, 0, 0, 0], ![F + 12 * G + 84 * H + 448 * I, E + 10 * F + 60 * G + 280 * H + 1120 * I, D + 8 * E + 40 * F + 160 * G + 560 * H + 1792 * I, C + 6 * D + 24 * E + 80 * F + 240 * G + 672 * H + 1792 * I, B + 4 * C + 12 * D + 32 * E + 80 * F + 192 * G + 448 * H + 1024 * I, A + 2 * B + 4 * C + 8 * D + 16 * E + 32 * F + 64 * G + 128 * H + 256 * I, 0, 0, 0], ![G + 14 * H + 112 * I, F + 12 * G + 84 * H + 448 * I, E + 10 * F + 60 * G + 280 * H + 1120 * I, D + 8 * E + 40 * F + 160 * G + 560 * H + 1792 * I, C + 6 * D + 24 * E + 80 * F + 240 * G + 672 * H + 1792 * I, B + 4 * C + 12 * D + 32 * E + 80 * F + 192 * G + 448 * H + 1024 * I, A + 2 * B + 4 * C + 8 * D + 16 * E + 32 * F + 64 * G + 128 * H + 256 * I, 0, 0], ![H + 16 * I, G + 14 * H + 112 * I, F + 12 * G + 84 * H + 448 * I, E + 10 * F + 60 * G + 280 * H + 1120 * I, D + 8 * E + 40 * F + 160 * G + 560 * H + 1792 * I, C + 6 * D + 24 * E + 80 * F + 240 * G + 672 * H + 1792 * I, B + 4 * C + 12 * D + 32 * E + 80 * F + 192 * G + 448 * H + 1024 * I, A + 2 * B + 4 * C + 8 * D + 16 * E + 32 * F + 64 * G + 128 * H + 256 * I, 0], ![I, H + 16 * I, G + 14 * H + 112 * I, F + 12 * G + 84 * H + 448 * I, E + 10 * F + 60 * G + 280 * H + 1120 * I, D + 8 * E + 40 * F + 160 * G + 560 * H + 1792 * I, C + 6 * D + 24 * E + 80 * F + 240 * G + 672 * H + 1792 * I, B + 4 * C + 12 * D + 32 * E + 80 * F + 192 * G + 448 * H + 1024 * I, A + 2 * B + 4 * C + 8 * D + 16 * E + 32 * F + 64 * G + 128 * H + 256 * I]])

def R75Phi19Q : ∀ A B C D E F G H I : ℤ, Matrix (Fin 9) (Fin 9) ℤ := fun A B C D E F G H I => (Matrix.of ![![0, -27 * I, -27 * H - 377 * I, -27 * G - 323 * H - 2265 * I, -27 * F - 269 * G - 1619 * H - 7538 * I, -27 * E - 215 * F - 1081 * G - 4300 * H - 15126 * I, -27 * D - 161 * E - 651 * F - 2138 * G - 6526 * H - 17941 * I, -27 * C - 107 * D - 329 * E - 836 * F - 2250 * G - 4889 * H - 12845 * I, -27 * B - 53 * C - 115 * D - 178 * E - 578 * F - 389 * G - 3067 * H + 42 * I], ![0, 121 * I, 121 * H + 1672 * I, 121 * G + 1430 * H + 9856 * I, 121 * F + 1188 * G + 6996 * H + 32371 * I, 121 * E + 946 * F + 4620 * G + 18379 * H + 63430 * I, 121 * D + 704 * E + 2728 * F + 9139 * G + 26672 * H + 75801 * I, 121 * C + 462 * D + 1320 * E + 3683 * F + 8394 * G + 22457 * H + 45574 * I, 121 * B + 220 * C + 396 * D + 1043 * E + 1028 * F + 5669 * G + 660 * H + 29911 * I], ![0, -242 * I, -242 * H - 3277 * I, -242 * G - 2793 * H - 18928 * I, -242 * F - 2309 * G - 13342 * H - 60984 * I, -242 * E - 1825 * F - 8724 * G - 34300 * H - 117081 * I, -242 * D - 1341 * E - 5074 * F - 16852 * G - 48481 * H - 137982 * I, -242 * C - 857 * D - 2392 * E - 6704 * F - 14777 * G - 41020 * H - 78469 * I, -242 * B - 373 * C - 678 * D - 1920 * E - 1369 * F - 11466 * G + 3571 * H - 65296 * I], ![0, 284 * I, 284 * H + 3714 * I, 284 * G + 3146 * H + 21003 * I, 284 * F + 2578 * G + 14711 * H + 65738 * I, 284 * E + 2010 * F + 9555 * G + 36316 * H + 124860 * I, 284 * D + 1442 * E + 5535 * F + 17206 * G + 52228 * H + 138307 * I, 284 * C + 874 * D + 2651 * E + 6136 * F + 17816 * G + 33851 * H + 101192 * I, 284 * B + 306 * C + 903 * D + 834 * E + 5544 * F - 1781 * G + 33490 * H - 30037 * I], ![0, -213 * I, -213 * H - 2683 * I, -213 * G - 2257 * H - 14701 * I, -213 * F - 1831 * G - 10187 * H - 44599 * I, -213 * E - 1405 * F - 6525 * G - 24225 * H - 83054 * I, -213 * D - 979 * E - 3715 * F - 11175 * G - 34604 * H - 87863 * I, -213 * C - 553 * D - 1757 * E - 3745 * F - 12254 * G - 18655 * H - 72808 * I, -213 * B - 127 * C - 651 * D - 231 * E - 4764 * F + 5853 * G - 35498 * H + 58696 * I], ![0, 105 * I, 105 * H + 1278 * I, 105 * G + 1068 * H + 6626 * I, 105 * F + 858 * G + 4490 * H + 19675 * I, 105 * E + 648 * F + 2774 * G + 10695 * H + 34449 * I, 105 * D + 438 * E + 1478 * F + 5147 * G + 13059 * H + 40219 * I, 105 * C + 228 * D + 602 * E + 2191 * F + 2765 * G + 14101 * H + 12656 * I, 105 * B + 18 * C + 146 * D + 987 * E - 1617 * F + 8571 * G - 15546 * H + 51400 * I], ![0, -35 * I, -35 * H - 392 * I, -35 * G - 322 * H - 1893 * I, -35 * F - 252 * G - 1249 * H - 5464 * I, -35 * E - 182 * F - 745 * G - 2966 * H - 8863 * I, -35 * D - 112 * E - 381 * F - 1476 * G - 2931 * H - 11882 * I, -35 * C - 42 * D - 157 * E - 714 * F + 21 * G - 6020 * H + 3664 * I, -35 * B + 28 * C - 73 * D - 400 * E + 1449 * F - 6062 * G + 15704 * H - 44512 * I], ![0, 8 * I, 8 * H + 69 * I, 8 * G + 53 * H + 326 * I, 8 * F + 37 * G + 220 * H + 815 * I, 8 * E + 21 * F + 146 * G + 375 * H + 1562 * I, 8 * D + 5 * E + 104 * F + 83 * G + 812 * H + 821 * I, 8 * C - 11 * D + 94 * E - 125 * F + 646 * G - 803 * H + 3556 * I, 8 * B - 27 * C + 116 * D - 313 * E + 896 * F - 2095 * G + 5162 * H - 11256 * I], ![0, -I, -H - 5 * I, -G - 3 * H - 28 * I, -F - G - 22 * H - 38 * I, -E + F - 20 * G + 6 * H - 191 * I, -D + 3 * E - 22 * F + 46 * G - 203 * H + 343 * I, -C + 5 * D - 28 * E + 90 * F - 295 * G + 749 * H - 2000 * I, -B + 7 * C - 38 * D + 146 * E - 475 * F + 1339 * G - 3498 * H + 8532 * I]])

theorem R75Phi19Sum9 {β : Type} [AddCommMonoid β] (f : Fin 9 → β) : (∑ k, f k) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  simp [Finset.sum_fin_eq_sum_range, Finset.sum_range_succ]

theorem R75Phi19Prod9 {β : Type} [CommMonoid β] (f : Fin 9 → β) : (∏ k, f k) = f 0 * f 1 * f 2 * f 3 * f 4 * f 5 * f 6 * f 7 * f 8 := by
  simp [Finset.prod_fin_eq_prod_range, Finset.prod_range_succ]

theorem R75Phi19E00 : ∀ A B C D E F G H I : ℤ, (R75Phi19M A B C D E F G H I * R75Phi19P) 0 0 = (R75Phi19P * R75Phi19T A B C D E F G H I) 0 0 + 19 * R75Phi19Q A B C D E F G H I 0 0 := by
  intro A B C D E F G H I
  simp [R75Phi19M, R75Phi19P, R75Phi19T, R75Phi19Q, Matrix.mul_apply, R75Phi19Sum9] <;> ring

theorem R75Phi19E01 : ∀ A B C D E F G H I : ℤ, (R75Phi19M A B C D E F G H I * R75Phi19P) 0 1 = (R75Phi19P * R75Phi19T A B C D E F G H I) 0 1 + 19 * R75Phi19Q A B C D E F G H I 0 1 := by
  intro A B C D E F G H I
  simp [R75Phi19M, R75Phi19P, R75Phi19T, R75Phi19Q, Matrix.mul_apply, R75Phi19Sum9] <;> ring

theorem R75Phi19E02 : ∀ A B C D E F G H I : ℤ, (R75Phi19M A B C D E F G H I * R75Phi19P) 0 2 = (R75Phi19P * R75Phi19T A B C D E F G H I) 0 2 + 19 * R75Phi19Q A B C D E F G H I 0 2 := by
  intro A B C D E F G H I
  simp [R75Phi19M, R75Phi19P, R75Phi19T, R75Phi19Q, Matrix.mul_apply, R75Phi19Sum9] <;> ring

theorem R75Phi19E03 : ∀ A B C D E F G H I : ℤ, (R75Phi19M A B C D E F G H I * R75Phi19P) 0 3 = (R75Phi19P * R75Phi19T A B C D E F G H I) 0 3 + 19 * R75Phi19Q A B C D E F G H I 0 3 := by
  intro A B C D E F G H I
  simp [R75Phi19M, R75Phi19P, R75Phi19T, R75Phi19Q, Matrix.mul_apply, R75Phi19Sum9] <;> ring

theorem R75Phi19E04 : ∀ A B C D E F G H I : ℤ, (R75Phi19M A B C D E F G H I * R75Phi19P) 0 4 = (R75Phi19P * R75Phi19T A B C D E F G H I) 0 4 + 19 * R75Phi19Q A B C D E F G H I 0 4 := by
  intro A B C D E F G H I
  simp [R75Phi19M, R75Phi19P, R75Phi19T, R75Phi19Q, Matrix.mul_apply, R75Phi19Sum9] <;> ring

theorem R75Phi19E05 : ∀ A B C D E F G H I : ℤ, (R75Phi19M A B C D E F G H I * R75Phi19P) 0 5 = (R75Phi19P * R75Phi19T A B C D E F G H I) 0 5 + 19 * R75Phi19Q A B C D E F G H I 0 5 := by
  intro A B C D E F G H I
  simp [R75Phi19M, R75Phi19P, R75Phi19T, R75Phi19Q, Matrix.mul_apply, R75Phi19Sum9] <;> ring

theorem R75Phi19E06 : ∀ A B C D E F G H I : ℤ, (R75Phi19M A B C D E F G H I * R75Phi19P) 0 6 = (R75Phi19P * R75Phi19T A B C D E F G H I) 0 6 + 19 * R75Phi19Q A B C D E F G H I 0 6 := by
  intro A B C D E F G H I
  simp [R75Phi19M, R75Phi19P, R75Phi19T, R75Phi19Q, Matrix.mul_apply, R75Phi19Sum9] <;> ring

theorem R75Phi19E07 : ∀ A B C D E F G H I : ℤ, (R75Phi19M A B C D E F G H I * R75Phi19P) 0 7 = (R75Phi19P * R75Phi19T A B C D E F G H I) 0 7 + 19 * R75Phi19Q A B C D E F G H I 0 7 := by
  intro A B C D E F G H I
  simp [R75Phi19M, R75Phi19P, R75Phi19T, R75Phi19Q, Matrix.mul_apply, R75Phi19Sum9] <;> ring

theorem R75Phi19E08 : ∀ A B C D E F G H I : ℤ, (R75Phi19M A B C D E F G H I * R75Phi19P) 0 8 = (R75Phi19P * R75Phi19T A B C D E F G H I) 0 8 + 19 * R75Phi19Q A B C D E F G H I 0 8 := by
  intro A B C D E F G H I
  simp [R75Phi19M, R75Phi19P, R75Phi19T, R75Phi19Q, Matrix.mul_apply, R75Phi19Sum9] <;> ring

theorem R75Phi19E10 : ∀ A B C D E F G H I : ℤ, (R75Phi19M A B C D E F G H I * R75Phi19P) 1 0 = (R75Phi19P * R75Phi19T A B C D E F G H I) 1 0 + 19 * R75Phi19Q A B C D E F G H I 1 0 := by
  intro A B C D E F G H I
  simp [R75Phi19M, R75Phi19P, R75Phi19T, R75Phi19Q, Matrix.mul_apply, R75Phi19Sum9] <;> ring

theorem R75Phi19E11 : ∀ A B C D E F G H I : ℤ, (R75Phi19M A B C D E F G H I * R75Phi19P) 1 1 = (R75Phi19P * R75Phi19T A B C D E F G H I) 1 1 + 19 * R75Phi19Q A B C D E F G H I 1 1 := by
  intro A B C D E F G H I
  simp [R75Phi19M, R75Phi19P, R75Phi19T, R75Phi19Q, Matrix.mul_apply, R75Phi19Sum9] <;> ring

theorem R75Phi19E12 : ∀ A B C D E F G H I : ℤ, (R75Phi19M A B C D E F G H I * R75Phi19P) 1 2 = (R75Phi19P * R75Phi19T A B C D E F G H I) 1 2 + 19 * R75Phi19Q A B C D E F G H I 1 2 := by
  intro A B C D E F G H I
  simp [R75Phi19M, R75Phi19P, R75Phi19T, R75Phi19Q, Matrix.mul_apply, R75Phi19Sum9] <;> ring

theorem R75Phi19E13 : ∀ A B C D E F G H I : ℤ, (R75Phi19M A B C D E F G H I * R75Phi19P) 1 3 = (R75Phi19P * R75Phi19T A B C D E F G H I) 1 3 + 19 * R75Phi19Q A B C D E F G H I 1 3 := by
  intro A B C D E F G H I
  simp [R75Phi19M, R75Phi19P, R75Phi19T, R75Phi19Q, Matrix.mul_apply, R75Phi19Sum9] <;> ring

theorem R75Phi19E14 : ∀ A B C D E F G H I : ℤ, (R75Phi19M A B C D E F G H I * R75Phi19P) 1 4 = (R75Phi19P * R75Phi19T A B C D E F G H I) 1 4 + 19 * R75Phi19Q A B C D E F G H I 1 4 := by
  intro A B C D E F G H I
  simp [R75Phi19M, R75Phi19P, R75Phi19T, R75Phi19Q, Matrix.mul_apply, R75Phi19Sum9] <;> ring

theorem R75Phi19E15 : ∀ A B C D E F G H I : ℤ, (R75Phi19M A B C D E F G H I * R75Phi19P) 1 5 = (R75Phi19P * R75Phi19T A B C D E F G H I) 1 5 + 19 * R75Phi19Q A B C D E F G H I 1 5 := by
  intro A B C D E F G H I
  simp [R75Phi19M, R75Phi19P, R75Phi19T, R75Phi19Q, Matrix.mul_apply, R75Phi19Sum9] <;> ring

theorem R75Phi19E16 : ∀ A B C D E F G H I : ℤ, (R75Phi19M A B C D E F G H I * R75Phi19P) 1 6 = (R75Phi19P * R75Phi19T A B C D E F G H I) 1 6 + 19 * R75Phi19Q A B C D E F G H I 1 6 := by
  intro A B C D E F G H I
  simp [R75Phi19M, R75Phi19P, R75Phi19T, R75Phi19Q, Matrix.mul_apply, R75Phi19Sum9] <;> ring

theorem R75Phi19E17 : ∀ A B C D E F G H I : ℤ, (R75Phi19M A B C D E F G H I * R75Phi19P) 1 7 = (R75Phi19P * R75Phi19T A B C D E F G H I) 1 7 + 19 * R75Phi19Q A B C D E F G H I 1 7 := by
  intro A B C D E F G H I
  simp [R75Phi19M, R75Phi19P, R75Phi19T, R75Phi19Q, Matrix.mul_apply, R75Phi19Sum9] <;> ring

theorem R75Phi19E18 : ∀ A B C D E F G H I : ℤ, (R75Phi19M A B C D E F G H I * R75Phi19P) 1 8 = (R75Phi19P * R75Phi19T A B C D E F G H I) 1 8 + 19 * R75Phi19Q A B C D E F G H I 1 8 := by
  intro A B C D E F G H I
  simp [R75Phi19M, R75Phi19P, R75Phi19T, R75Phi19Q, Matrix.mul_apply, R75Phi19Sum9] <;> ring

theorem R75Phi19E20 : ∀ A B C D E F G H I : ℤ, (R75Phi19M A B C D E F G H I * R75Phi19P) 2 0 = (R75Phi19P * R75Phi19T A B C D E F G H I) 2 0 + 19 * R75Phi19Q A B C D E F G H I 2 0 := by
  intro A B C D E F G H I
  simp [R75Phi19M, R75Phi19P, R75Phi19T, R75Phi19Q, Matrix.mul_apply, R75Phi19Sum9] <;> ring

theorem R75Phi19E21 : ∀ A B C D E F G H I : ℤ, (R75Phi19M A B C D E F G H I * R75Phi19P) 2 1 = (R75Phi19P * R75Phi19T A B C D E F G H I) 2 1 + 19 * R75Phi19Q A B C D E F G H I 2 1 := by
  intro A B C D E F G H I
  simp [R75Phi19M, R75Phi19P, R75Phi19T, R75Phi19Q, Matrix.mul_apply, R75Phi19Sum9] <;> ring

theorem R75Phi19E22 : ∀ A B C D E F G H I : ℤ, (R75Phi19M A B C D E F G H I * R75Phi19P) 2 2 = (R75Phi19P * R75Phi19T A B C D E F G H I) 2 2 + 19 * R75Phi19Q A B C D E F G H I 2 2 := by
  intro A B C D E F G H I
  simp [R75Phi19M, R75Phi19P, R75Phi19T, R75Phi19Q, Matrix.mul_apply, R75Phi19Sum9] <;> ring

theorem R75Phi19E23 : ∀ A B C D E F G H I : ℤ, (R75Phi19M A B C D E F G H I * R75Phi19P) 2 3 = (R75Phi19P * R75Phi19T A B C D E F G H I) 2 3 + 19 * R75Phi19Q A B C D E F G H I 2 3 := by
  intro A B C D E F G H I
  simp [R75Phi19M, R75Phi19P, R75Phi19T, R75Phi19Q, Matrix.mul_apply, R75Phi19Sum9] <;> ring

theorem R75Phi19E24 : ∀ A B C D E F G H I : ℤ, (R75Phi19M A B C D E F G H I * R75Phi19P) 2 4 = (R75Phi19P * R75Phi19T A B C D E F G H I) 2 4 + 19 * R75Phi19Q A B C D E F G H I 2 4 := by
  intro A B C D E F G H I
  simp [R75Phi19M, R75Phi19P, R75Phi19T, R75Phi19Q, Matrix.mul_apply, R75Phi19Sum9] <;> ring

theorem R75Phi19E25 : ∀ A B C D E F G H I : ℤ, (R75Phi19M A B C D E F G H I * R75Phi19P) 2 5 = (R75Phi19P * R75Phi19T A B C D E F G H I) 2 5 + 19 * R75Phi19Q A B C D E F G H I 2 5 := by
  intro A B C D E F G H I
  simp [R75Phi19M, R75Phi19P, R75Phi19T, R75Phi19Q, Matrix.mul_apply, R75Phi19Sum9] <;> ring

theorem R75Phi19E26 : ∀ A B C D E F G H I : ℤ, (R75Phi19M A B C D E F G H I * R75Phi19P) 2 6 = (R75Phi19P * R75Phi19T A B C D E F G H I) 2 6 + 19 * R75Phi19Q A B C D E F G H I 2 6 := by
  intro A B C D E F G H I
  simp [R75Phi19M, R75Phi19P, R75Phi19T, R75Phi19Q, Matrix.mul_apply, R75Phi19Sum9] <;> ring

theorem R75Phi19E27 : ∀ A B C D E F G H I : ℤ, (R75Phi19M A B C D E F G H I * R75Phi19P) 2 7 = (R75Phi19P * R75Phi19T A B C D E F G H I) 2 7 + 19 * R75Phi19Q A B C D E F G H I 2 7 := by
  intro A B C D E F G H I
  simp [R75Phi19M, R75Phi19P, R75Phi19T, R75Phi19Q, Matrix.mul_apply, R75Phi19Sum9] <;> ring

theorem R75Phi19E28 : ∀ A B C D E F G H I : ℤ, (R75Phi19M A B C D E F G H I * R75Phi19P) 2 8 = (R75Phi19P * R75Phi19T A B C D E F G H I) 2 8 + 19 * R75Phi19Q A B C D E F G H I 2 8 := by
  intro A B C D E F G H I
  simp [R75Phi19M, R75Phi19P, R75Phi19T, R75Phi19Q, Matrix.mul_apply, R75Phi19Sum9] <;> ring

theorem R75Phi19E30 : ∀ A B C D E F G H I : ℤ, (R75Phi19M A B C D E F G H I * R75Phi19P) 3 0 = (R75Phi19P * R75Phi19T A B C D E F G H I) 3 0 + 19 * R75Phi19Q A B C D E F G H I 3 0 := by
  intro A B C D E F G H I
  simp [R75Phi19M, R75Phi19P, R75Phi19T, R75Phi19Q, Matrix.mul_apply, R75Phi19Sum9] <;> ring

theorem R75Phi19E31 : ∀ A B C D E F G H I : ℤ, (R75Phi19M A B C D E F G H I * R75Phi19P) 3 1 = (R75Phi19P * R75Phi19T A B C D E F G H I) 3 1 + 19 * R75Phi19Q A B C D E F G H I 3 1 := by
  intro A B C D E F G H I
  simp [R75Phi19M, R75Phi19P, R75Phi19T, R75Phi19Q, Matrix.mul_apply, R75Phi19Sum9] <;> ring

theorem R75Phi19E32 : ∀ A B C D E F G H I : ℤ, (R75Phi19M A B C D E F G H I * R75Phi19P) 3 2 = (R75Phi19P * R75Phi19T A B C D E F G H I) 3 2 + 19 * R75Phi19Q A B C D E F G H I 3 2 := by
  intro A B C D E F G H I
  simp [R75Phi19M, R75Phi19P, R75Phi19T, R75Phi19Q, Matrix.mul_apply, R75Phi19Sum9] <;> ring

theorem R75Phi19E33 : ∀ A B C D E F G H I : ℤ, (R75Phi19M A B C D E F G H I * R75Phi19P) 3 3 = (R75Phi19P * R75Phi19T A B C D E F G H I) 3 3 + 19 * R75Phi19Q A B C D E F G H I 3 3 := by
  intro A B C D E F G H I
  simp [R75Phi19M, R75Phi19P, R75Phi19T, R75Phi19Q, Matrix.mul_apply, R75Phi19Sum9] <;> ring

theorem R75Phi19E34 : ∀ A B C D E F G H I : ℤ, (R75Phi19M A B C D E F G H I * R75Phi19P) 3 4 = (R75Phi19P * R75Phi19T A B C D E F G H I) 3 4 + 19 * R75Phi19Q A B C D E F G H I 3 4 := by
  intro A B C D E F G H I
  simp [R75Phi19M, R75Phi19P, R75Phi19T, R75Phi19Q, Matrix.mul_apply, R75Phi19Sum9] <;> ring

theorem R75Phi19E35 : ∀ A B C D E F G H I : ℤ, (R75Phi19M A B C D E F G H I * R75Phi19P) 3 5 = (R75Phi19P * R75Phi19T A B C D E F G H I) 3 5 + 19 * R75Phi19Q A B C D E F G H I 3 5 := by
  intro A B C D E F G H I
  simp [R75Phi19M, R75Phi19P, R75Phi19T, R75Phi19Q, Matrix.mul_apply, R75Phi19Sum9] <;> ring

theorem R75Phi19E36 : ∀ A B C D E F G H I : ℤ, (R75Phi19M A B C D E F G H I * R75Phi19P) 3 6 = (R75Phi19P * R75Phi19T A B C D E F G H I) 3 6 + 19 * R75Phi19Q A B C D E F G H I 3 6 := by
  intro A B C D E F G H I
  simp [R75Phi19M, R75Phi19P, R75Phi19T, R75Phi19Q, Matrix.mul_apply, R75Phi19Sum9] <;> ring

theorem R75Phi19E37 : ∀ A B C D E F G H I : ℤ, (R75Phi19M A B C D E F G H I * R75Phi19P) 3 7 = (R75Phi19P * R75Phi19T A B C D E F G H I) 3 7 + 19 * R75Phi19Q A B C D E F G H I 3 7 := by
  intro A B C D E F G H I
  simp [R75Phi19M, R75Phi19P, R75Phi19T, R75Phi19Q, Matrix.mul_apply, R75Phi19Sum9] <;> ring

theorem R75Phi19E38 : ∀ A B C D E F G H I : ℤ, (R75Phi19M A B C D E F G H I * R75Phi19P) 3 8 = (R75Phi19P * R75Phi19T A B C D E F G H I) 3 8 + 19 * R75Phi19Q A B C D E F G H I 3 8 := by
  intro A B C D E F G H I
  simp [R75Phi19M, R75Phi19P, R75Phi19T, R75Phi19Q, Matrix.mul_apply, R75Phi19Sum9] <;> ring

theorem R75Phi19E40 : ∀ A B C D E F G H I : ℤ, (R75Phi19M A B C D E F G H I * R75Phi19P) 4 0 = (R75Phi19P * R75Phi19T A B C D E F G H I) 4 0 + 19 * R75Phi19Q A B C D E F G H I 4 0 := by
  intro A B C D E F G H I
  simp [R75Phi19M, R75Phi19P, R75Phi19T, R75Phi19Q, Matrix.mul_apply, R75Phi19Sum9] <;> ring

theorem R75Phi19E41 : ∀ A B C D E F G H I : ℤ, (R75Phi19M A B C D E F G H I * R75Phi19P) 4 1 = (R75Phi19P * R75Phi19T A B C D E F G H I) 4 1 + 19 * R75Phi19Q A B C D E F G H I 4 1 := by
  intro A B C D E F G H I
  simp [R75Phi19M, R75Phi19P, R75Phi19T, R75Phi19Q, Matrix.mul_apply, R75Phi19Sum9] <;> ring

theorem R75Phi19E42 : ∀ A B C D E F G H I : ℤ, (R75Phi19M A B C D E F G H I * R75Phi19P) 4 2 = (R75Phi19P * R75Phi19T A B C D E F G H I) 4 2 + 19 * R75Phi19Q A B C D E F G H I 4 2 := by
  intro A B C D E F G H I
  simp [R75Phi19M, R75Phi19P, R75Phi19T, R75Phi19Q, Matrix.mul_apply, R75Phi19Sum9] <;> ring

theorem R75Phi19E43 : ∀ A B C D E F G H I : ℤ, (R75Phi19M A B C D E F G H I * R75Phi19P) 4 3 = (R75Phi19P * R75Phi19T A B C D E F G H I) 4 3 + 19 * R75Phi19Q A B C D E F G H I 4 3 := by
  intro A B C D E F G H I
  simp [R75Phi19M, R75Phi19P, R75Phi19T, R75Phi19Q, Matrix.mul_apply, R75Phi19Sum9] <;> ring

theorem R75Phi19E44 : ∀ A B C D E F G H I : ℤ, (R75Phi19M A B C D E F G H I * R75Phi19P) 4 4 = (R75Phi19P * R75Phi19T A B C D E F G H I) 4 4 + 19 * R75Phi19Q A B C D E F G H I 4 4 := by
  intro A B C D E F G H I
  simp [R75Phi19M, R75Phi19P, R75Phi19T, R75Phi19Q, Matrix.mul_apply, R75Phi19Sum9] <;> ring

theorem R75Phi19E45 : ∀ A B C D E F G H I : ℤ, (R75Phi19M A B C D E F G H I * R75Phi19P) 4 5 = (R75Phi19P * R75Phi19T A B C D E F G H I) 4 5 + 19 * R75Phi19Q A B C D E F G H I 4 5 := by
  intro A B C D E F G H I
  simp [R75Phi19M, R75Phi19P, R75Phi19T, R75Phi19Q, Matrix.mul_apply, R75Phi19Sum9] <;> ring

theorem R75Phi19E46 : ∀ A B C D E F G H I : ℤ, (R75Phi19M A B C D E F G H I * R75Phi19P) 4 6 = (R75Phi19P * R75Phi19T A B C D E F G H I) 4 6 + 19 * R75Phi19Q A B C D E F G H I 4 6 := by
  intro A B C D E F G H I
  simp [R75Phi19M, R75Phi19P, R75Phi19T, R75Phi19Q, Matrix.mul_apply, R75Phi19Sum9] <;> ring

theorem R75Phi19E47 : ∀ A B C D E F G H I : ℤ, (R75Phi19M A B C D E F G H I * R75Phi19P) 4 7 = (R75Phi19P * R75Phi19T A B C D E F G H I) 4 7 + 19 * R75Phi19Q A B C D E F G H I 4 7 := by
  intro A B C D E F G H I
  simp [R75Phi19M, R75Phi19P, R75Phi19T, R75Phi19Q, Matrix.mul_apply, R75Phi19Sum9] <;> ring

theorem R75Phi19E48 : ∀ A B C D E F G H I : ℤ, (R75Phi19M A B C D E F G H I * R75Phi19P) 4 8 = (R75Phi19P * R75Phi19T A B C D E F G H I) 4 8 + 19 * R75Phi19Q A B C D E F G H I 4 8 := by
  intro A B C D E F G H I
  simp [R75Phi19M, R75Phi19P, R75Phi19T, R75Phi19Q, Matrix.mul_apply, R75Phi19Sum9] <;> ring

theorem R75Phi19E50 : ∀ A B C D E F G H I : ℤ, (R75Phi19M A B C D E F G H I * R75Phi19P) 5 0 = (R75Phi19P * R75Phi19T A B C D E F G H I) 5 0 + 19 * R75Phi19Q A B C D E F G H I 5 0 := by
  intro A B C D E F G H I
  simp [R75Phi19M, R75Phi19P, R75Phi19T, R75Phi19Q, Matrix.mul_apply, R75Phi19Sum9] <;> ring

theorem R75Phi19E51 : ∀ A B C D E F G H I : ℤ, (R75Phi19M A B C D E F G H I * R75Phi19P) 5 1 = (R75Phi19P * R75Phi19T A B C D E F G H I) 5 1 + 19 * R75Phi19Q A B C D E F G H I 5 1 := by
  intro A B C D E F G H I
  simp [R75Phi19M, R75Phi19P, R75Phi19T, R75Phi19Q, Matrix.mul_apply, R75Phi19Sum9] <;> ring

theorem R75Phi19E52 : ∀ A B C D E F G H I : ℤ, (R75Phi19M A B C D E F G H I * R75Phi19P) 5 2 = (R75Phi19P * R75Phi19T A B C D E F G H I) 5 2 + 19 * R75Phi19Q A B C D E F G H I 5 2 := by
  intro A B C D E F G H I
  simp [R75Phi19M, R75Phi19P, R75Phi19T, R75Phi19Q, Matrix.mul_apply, R75Phi19Sum9] <;> ring

theorem R75Phi19E53 : ∀ A B C D E F G H I : ℤ, (R75Phi19M A B C D E F G H I * R75Phi19P) 5 3 = (R75Phi19P * R75Phi19T A B C D E F G H I) 5 3 + 19 * R75Phi19Q A B C D E F G H I 5 3 := by
  intro A B C D E F G H I
  simp [R75Phi19M, R75Phi19P, R75Phi19T, R75Phi19Q, Matrix.mul_apply, R75Phi19Sum9] <;> ring

theorem R75Phi19E54 : ∀ A B C D E F G H I : ℤ, (R75Phi19M A B C D E F G H I * R75Phi19P) 5 4 = (R75Phi19P * R75Phi19T A B C D E F G H I) 5 4 + 19 * R75Phi19Q A B C D E F G H I 5 4 := by
  intro A B C D E F G H I
  simp [R75Phi19M, R75Phi19P, R75Phi19T, R75Phi19Q, Matrix.mul_apply, R75Phi19Sum9] <;> ring

theorem R75Phi19E55 : ∀ A B C D E F G H I : ℤ, (R75Phi19M A B C D E F G H I * R75Phi19P) 5 5 = (R75Phi19P * R75Phi19T A B C D E F G H I) 5 5 + 19 * R75Phi19Q A B C D E F G H I 5 5 := by
  intro A B C D E F G H I
  simp [R75Phi19M, R75Phi19P, R75Phi19T, R75Phi19Q, Matrix.mul_apply, R75Phi19Sum9] <;> ring

theorem R75Phi19E56 : ∀ A B C D E F G H I : ℤ, (R75Phi19M A B C D E F G H I * R75Phi19P) 5 6 = (R75Phi19P * R75Phi19T A B C D E F G H I) 5 6 + 19 * R75Phi19Q A B C D E F G H I 5 6 := by
  intro A B C D E F G H I
  simp [R75Phi19M, R75Phi19P, R75Phi19T, R75Phi19Q, Matrix.mul_apply, R75Phi19Sum9] <;> ring

theorem R75Phi19E57 : ∀ A B C D E F G H I : ℤ, (R75Phi19M A B C D E F G H I * R75Phi19P) 5 7 = (R75Phi19P * R75Phi19T A B C D E F G H I) 5 7 + 19 * R75Phi19Q A B C D E F G H I 5 7 := by
  intro A B C D E F G H I
  simp [R75Phi19M, R75Phi19P, R75Phi19T, R75Phi19Q, Matrix.mul_apply, R75Phi19Sum9] <;> ring

theorem R75Phi19E58 : ∀ A B C D E F G H I : ℤ, (R75Phi19M A B C D E F G H I * R75Phi19P) 5 8 = (R75Phi19P * R75Phi19T A B C D E F G H I) 5 8 + 19 * R75Phi19Q A B C D E F G H I 5 8 := by
  intro A B C D E F G H I
  simp [R75Phi19M, R75Phi19P, R75Phi19T, R75Phi19Q, Matrix.mul_apply, R75Phi19Sum9] <;> ring

theorem R75Phi19E60 : ∀ A B C D E F G H I : ℤ, (R75Phi19M A B C D E F G H I * R75Phi19P) 6 0 = (R75Phi19P * R75Phi19T A B C D E F G H I) 6 0 + 19 * R75Phi19Q A B C D E F G H I 6 0 := by
  intro A B C D E F G H I
  simp [R75Phi19M, R75Phi19P, R75Phi19T, R75Phi19Q, Matrix.mul_apply, R75Phi19Sum9] <;> ring

theorem R75Phi19E61 : ∀ A B C D E F G H I : ℤ, (R75Phi19M A B C D E F G H I * R75Phi19P) 6 1 = (R75Phi19P * R75Phi19T A B C D E F G H I) 6 1 + 19 * R75Phi19Q A B C D E F G H I 6 1 := by
  intro A B C D E F G H I
  simp [R75Phi19M, R75Phi19P, R75Phi19T, R75Phi19Q, Matrix.mul_apply, R75Phi19Sum9] <;> ring

theorem R75Phi19E62 : ∀ A B C D E F G H I : ℤ, (R75Phi19M A B C D E F G H I * R75Phi19P) 6 2 = (R75Phi19P * R75Phi19T A B C D E F G H I) 6 2 + 19 * R75Phi19Q A B C D E F G H I 6 2 := by
  intro A B C D E F G H I
  simp [R75Phi19M, R75Phi19P, R75Phi19T, R75Phi19Q, Matrix.mul_apply, R75Phi19Sum9] <;> ring

theorem R75Phi19E63 : ∀ A B C D E F G H I : ℤ, (R75Phi19M A B C D E F G H I * R75Phi19P) 6 3 = (R75Phi19P * R75Phi19T A B C D E F G H I) 6 3 + 19 * R75Phi19Q A B C D E F G H I 6 3 := by
  intro A B C D E F G H I
  simp [R75Phi19M, R75Phi19P, R75Phi19T, R75Phi19Q, Matrix.mul_apply, R75Phi19Sum9] <;> ring

theorem R75Phi19E64 : ∀ A B C D E F G H I : ℤ, (R75Phi19M A B C D E F G H I * R75Phi19P) 6 4 = (R75Phi19P * R75Phi19T A B C D E F G H I) 6 4 + 19 * R75Phi19Q A B C D E F G H I 6 4 := by
  intro A B C D E F G H I
  simp [R75Phi19M, R75Phi19P, R75Phi19T, R75Phi19Q, Matrix.mul_apply, R75Phi19Sum9] <;> ring

theorem R75Phi19E65 : ∀ A B C D E F G H I : ℤ, (R75Phi19M A B C D E F G H I * R75Phi19P) 6 5 = (R75Phi19P * R75Phi19T A B C D E F G H I) 6 5 + 19 * R75Phi19Q A B C D E F G H I 6 5 := by
  intro A B C D E F G H I
  simp [R75Phi19M, R75Phi19P, R75Phi19T, R75Phi19Q, Matrix.mul_apply, R75Phi19Sum9] <;> ring

theorem R75Phi19E66 : ∀ A B C D E F G H I : ℤ, (R75Phi19M A B C D E F G H I * R75Phi19P) 6 6 = (R75Phi19P * R75Phi19T A B C D E F G H I) 6 6 + 19 * R75Phi19Q A B C D E F G H I 6 6 := by
  intro A B C D E F G H I
  simp [R75Phi19M, R75Phi19P, R75Phi19T, R75Phi19Q, Matrix.mul_apply, R75Phi19Sum9] <;> ring

theorem R75Phi19E67 : ∀ A B C D E F G H I : ℤ, (R75Phi19M A B C D E F G H I * R75Phi19P) 6 7 = (R75Phi19P * R75Phi19T A B C D E F G H I) 6 7 + 19 * R75Phi19Q A B C D E F G H I 6 7 := by
  intro A B C D E F G H I
  simp [R75Phi19M, R75Phi19P, R75Phi19T, R75Phi19Q, Matrix.mul_apply, R75Phi19Sum9] <;> ring

theorem R75Phi19E68 : ∀ A B C D E F G H I : ℤ, (R75Phi19M A B C D E F G H I * R75Phi19P) 6 8 = (R75Phi19P * R75Phi19T A B C D E F G H I) 6 8 + 19 * R75Phi19Q A B C D E F G H I 6 8 := by
  intro A B C D E F G H I
  simp [R75Phi19M, R75Phi19P, R75Phi19T, R75Phi19Q, Matrix.mul_apply, R75Phi19Sum9] <;> ring

theorem R75Phi19E70 : ∀ A B C D E F G H I : ℤ, (R75Phi19M A B C D E F G H I * R75Phi19P) 7 0 = (R75Phi19P * R75Phi19T A B C D E F G H I) 7 0 + 19 * R75Phi19Q A B C D E F G H I 7 0 := by
  intro A B C D E F G H I
  simp [R75Phi19M, R75Phi19P, R75Phi19T, R75Phi19Q, Matrix.mul_apply, R75Phi19Sum9] <;> ring

theorem R75Phi19E71 : ∀ A B C D E F G H I : ℤ, (R75Phi19M A B C D E F G H I * R75Phi19P) 7 1 = (R75Phi19P * R75Phi19T A B C D E F G H I) 7 1 + 19 * R75Phi19Q A B C D E F G H I 7 1 := by
  intro A B C D E F G H I
  simp [R75Phi19M, R75Phi19P, R75Phi19T, R75Phi19Q, Matrix.mul_apply, R75Phi19Sum9] <;> ring

theorem R75Phi19E72 : ∀ A B C D E F G H I : ℤ, (R75Phi19M A B C D E F G H I * R75Phi19P) 7 2 = (R75Phi19P * R75Phi19T A B C D E F G H I) 7 2 + 19 * R75Phi19Q A B C D E F G H I 7 2 := by
  intro A B C D E F G H I
  simp [R75Phi19M, R75Phi19P, R75Phi19T, R75Phi19Q, Matrix.mul_apply, R75Phi19Sum9] <;> ring

theorem R75Phi19E73 : ∀ A B C D E F G H I : ℤ, (R75Phi19M A B C D E F G H I * R75Phi19P) 7 3 = (R75Phi19P * R75Phi19T A B C D E F G H I) 7 3 + 19 * R75Phi19Q A B C D E F G H I 7 3 := by
  intro A B C D E F G H I
  simp [R75Phi19M, R75Phi19P, R75Phi19T, R75Phi19Q, Matrix.mul_apply, R75Phi19Sum9] <;> ring

theorem R75Phi19E74 : ∀ A B C D E F G H I : ℤ, (R75Phi19M A B C D E F G H I * R75Phi19P) 7 4 = (R75Phi19P * R75Phi19T A B C D E F G H I) 7 4 + 19 * R75Phi19Q A B C D E F G H I 7 4 := by
  intro A B C D E F G H I
  simp [R75Phi19M, R75Phi19P, R75Phi19T, R75Phi19Q, Matrix.mul_apply, R75Phi19Sum9] <;> ring

theorem R75Phi19E75 : ∀ A B C D E F G H I : ℤ, (R75Phi19M A B C D E F G H I * R75Phi19P) 7 5 = (R75Phi19P * R75Phi19T A B C D E F G H I) 7 5 + 19 * R75Phi19Q A B C D E F G H I 7 5 := by
  intro A B C D E F G H I
  simp [R75Phi19M, R75Phi19P, R75Phi19T, R75Phi19Q, Matrix.mul_apply, R75Phi19Sum9] <;> ring

theorem R75Phi19E76 : ∀ A B C D E F G H I : ℤ, (R75Phi19M A B C D E F G H I * R75Phi19P) 7 6 = (R75Phi19P * R75Phi19T A B C D E F G H I) 7 6 + 19 * R75Phi19Q A B C D E F G H I 7 6 := by
  intro A B C D E F G H I
  simp [R75Phi19M, R75Phi19P, R75Phi19T, R75Phi19Q, Matrix.mul_apply, R75Phi19Sum9] <;> ring

theorem R75Phi19E77 : ∀ A B C D E F G H I : ℤ, (R75Phi19M A B C D E F G H I * R75Phi19P) 7 7 = (R75Phi19P * R75Phi19T A B C D E F G H I) 7 7 + 19 * R75Phi19Q A B C D E F G H I 7 7 := by
  intro A B C D E F G H I
  simp [R75Phi19M, R75Phi19P, R75Phi19T, R75Phi19Q, Matrix.mul_apply, R75Phi19Sum9] <;> ring

theorem R75Phi19E78 : ∀ A B C D E F G H I : ℤ, (R75Phi19M A B C D E F G H I * R75Phi19P) 7 8 = (R75Phi19P * R75Phi19T A B C D E F G H I) 7 8 + 19 * R75Phi19Q A B C D E F G H I 7 8 := by
  intro A B C D E F G H I
  simp [R75Phi19M, R75Phi19P, R75Phi19T, R75Phi19Q, Matrix.mul_apply, R75Phi19Sum9] <;> ring

theorem R75Phi19E80 : ∀ A B C D E F G H I : ℤ, (R75Phi19M A B C D E F G H I * R75Phi19P) 8 0 = (R75Phi19P * R75Phi19T A B C D E F G H I) 8 0 + 19 * R75Phi19Q A B C D E F G H I 8 0 := by
  intro A B C D E F G H I
  simp [R75Phi19M, R75Phi19P, R75Phi19T, R75Phi19Q, Matrix.mul_apply, R75Phi19Sum9] <;> ring

theorem R75Phi19E81 : ∀ A B C D E F G H I : ℤ, (R75Phi19M A B C D E F G H I * R75Phi19P) 8 1 = (R75Phi19P * R75Phi19T A B C D E F G H I) 8 1 + 19 * R75Phi19Q A B C D E F G H I 8 1 := by
  intro A B C D E F G H I
  simp [R75Phi19M, R75Phi19P, R75Phi19T, R75Phi19Q, Matrix.mul_apply, R75Phi19Sum9] <;> ring

theorem R75Phi19E82 : ∀ A B C D E F G H I : ℤ, (R75Phi19M A B C D E F G H I * R75Phi19P) 8 2 = (R75Phi19P * R75Phi19T A B C D E F G H I) 8 2 + 19 * R75Phi19Q A B C D E F G H I 8 2 := by
  intro A B C D E F G H I
  simp [R75Phi19M, R75Phi19P, R75Phi19T, R75Phi19Q, Matrix.mul_apply, R75Phi19Sum9] <;> ring

theorem R75Phi19E83 : ∀ A B C D E F G H I : ℤ, (R75Phi19M A B C D E F G H I * R75Phi19P) 8 3 = (R75Phi19P * R75Phi19T A B C D E F G H I) 8 3 + 19 * R75Phi19Q A B C D E F G H I 8 3 := by
  intro A B C D E F G H I
  simp [R75Phi19M, R75Phi19P, R75Phi19T, R75Phi19Q, Matrix.mul_apply, R75Phi19Sum9] <;> ring

theorem R75Phi19E84 : ∀ A B C D E F G H I : ℤ, (R75Phi19M A B C D E F G H I * R75Phi19P) 8 4 = (R75Phi19P * R75Phi19T A B C D E F G H I) 8 4 + 19 * R75Phi19Q A B C D E F G H I 8 4 := by
  intro A B C D E F G H I
  simp [R75Phi19M, R75Phi19P, R75Phi19T, R75Phi19Q, Matrix.mul_apply, R75Phi19Sum9] <;> ring

theorem R75Phi19E85 : ∀ A B C D E F G H I : ℤ, (R75Phi19M A B C D E F G H I * R75Phi19P) 8 5 = (R75Phi19P * R75Phi19T A B C D E F G H I) 8 5 + 19 * R75Phi19Q A B C D E F G H I 8 5 := by
  intro A B C D E F G H I
  simp [R75Phi19M, R75Phi19P, R75Phi19T, R75Phi19Q, Matrix.mul_apply, R75Phi19Sum9] <;> ring

theorem R75Phi19E86 : ∀ A B C D E F G H I : ℤ, (R75Phi19M A B C D E F G H I * R75Phi19P) 8 6 = (R75Phi19P * R75Phi19T A B C D E F G H I) 8 6 + 19 * R75Phi19Q A B C D E F G H I 8 6 := by
  intro A B C D E F G H I
  simp [R75Phi19M, R75Phi19P, R75Phi19T, R75Phi19Q, Matrix.mul_apply, R75Phi19Sum9] <;> ring

theorem R75Phi19E87 : ∀ A B C D E F G H I : ℤ, (R75Phi19M A B C D E F G H I * R75Phi19P) 8 7 = (R75Phi19P * R75Phi19T A B C D E F G H I) 8 7 + 19 * R75Phi19Q A B C D E F G H I 8 7 := by
  intro A B C D E F G H I
  simp [R75Phi19M, R75Phi19P, R75Phi19T, R75Phi19Q, Matrix.mul_apply, R75Phi19Sum9] <;> ring

theorem R75Phi19E88 : ∀ A B C D E F G H I : ℤ, (R75Phi19M A B C D E F G H I * R75Phi19P) 8 8 = (R75Phi19P * R75Phi19T A B C D E F G H I) 8 8 + 19 * R75Phi19Q A B C D E F G H I 8 8 := by
  intro A B C D E F G H I
  simp [R75Phi19M, R75Phi19P, R75Phi19T, R75Phi19Q, Matrix.mul_apply, R75Phi19Sum9] <;> ring

theorem R75Phi19C00 : ∀ A B C D E F G H I : ℤ, ((R75Phi19M A B C D E F G H I).map (Int.castRingHom (ZMod 19)) * R75Phi19P.map (Int.castRingHom (ZMod 19))) 0 0 = (R75Phi19P.map (Int.castRingHom (ZMod 19)) * (R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 0 0 := by
  intro A B C D E F G H I
  have h := congrArg (Int.castRingHom (ZMod 19)) (R75Phi19E00 A B C D E F G H I)
  rw [← Matrix.map_mul, ← Matrix.map_mul]
  simp only [Matrix.map_apply]
  rw [h]
  change (((R75Phi19P * R75Phi19T A B C D E F G H I) 0 0 + 19 * R75Phi19Q A B C D E F G H I 0 0 : ℤ) : ZMod 19) = (((R75Phi19P * R75Phi19T A B C D E F G H I) 0 0 : ℤ) : ZMod 19)
  push_cast
  rw [show (19 : ZMod 19) = 0 by decide]
  simp

theorem R75Phi19C01 : ∀ A B C D E F G H I : ℤ, ((R75Phi19M A B C D E F G H I).map (Int.castRingHom (ZMod 19)) * R75Phi19P.map (Int.castRingHom (ZMod 19))) 0 1 = (R75Phi19P.map (Int.castRingHom (ZMod 19)) * (R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 0 1 := by
  intro A B C D E F G H I
  have h := congrArg (Int.castRingHom (ZMod 19)) (R75Phi19E01 A B C D E F G H I)
  rw [← Matrix.map_mul, ← Matrix.map_mul]
  simp only [Matrix.map_apply]
  rw [h]
  change (((R75Phi19P * R75Phi19T A B C D E F G H I) 0 1 + 19 * R75Phi19Q A B C D E F G H I 0 1 : ℤ) : ZMod 19) = (((R75Phi19P * R75Phi19T A B C D E F G H I) 0 1 : ℤ) : ZMod 19)
  push_cast
  rw [show (19 : ZMod 19) = 0 by decide]
  simp

theorem R75Phi19C02 : ∀ A B C D E F G H I : ℤ, ((R75Phi19M A B C D E F G H I).map (Int.castRingHom (ZMod 19)) * R75Phi19P.map (Int.castRingHom (ZMod 19))) 0 2 = (R75Phi19P.map (Int.castRingHom (ZMod 19)) * (R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 0 2 := by
  intro A B C D E F G H I
  have h := congrArg (Int.castRingHom (ZMod 19)) (R75Phi19E02 A B C D E F G H I)
  rw [← Matrix.map_mul, ← Matrix.map_mul]
  simp only [Matrix.map_apply]
  rw [h]
  change (((R75Phi19P * R75Phi19T A B C D E F G H I) 0 2 + 19 * R75Phi19Q A B C D E F G H I 0 2 : ℤ) : ZMod 19) = (((R75Phi19P * R75Phi19T A B C D E F G H I) 0 2 : ℤ) : ZMod 19)
  push_cast
  rw [show (19 : ZMod 19) = 0 by decide]
  simp

theorem R75Phi19C03 : ∀ A B C D E F G H I : ℤ, ((R75Phi19M A B C D E F G H I).map (Int.castRingHom (ZMod 19)) * R75Phi19P.map (Int.castRingHom (ZMod 19))) 0 3 = (R75Phi19P.map (Int.castRingHom (ZMod 19)) * (R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 0 3 := by
  intro A B C D E F G H I
  have h := congrArg (Int.castRingHom (ZMod 19)) (R75Phi19E03 A B C D E F G H I)
  rw [← Matrix.map_mul, ← Matrix.map_mul]
  simp only [Matrix.map_apply]
  rw [h]
  change (((R75Phi19P * R75Phi19T A B C D E F G H I) 0 3 + 19 * R75Phi19Q A B C D E F G H I 0 3 : ℤ) : ZMod 19) = (((R75Phi19P * R75Phi19T A B C D E F G H I) 0 3 : ℤ) : ZMod 19)
  push_cast
  rw [show (19 : ZMod 19) = 0 by decide]
  simp

theorem R75Phi19C04 : ∀ A B C D E F G H I : ℤ, ((R75Phi19M A B C D E F G H I).map (Int.castRingHom (ZMod 19)) * R75Phi19P.map (Int.castRingHom (ZMod 19))) 0 4 = (R75Phi19P.map (Int.castRingHom (ZMod 19)) * (R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 0 4 := by
  intro A B C D E F G H I
  have h := congrArg (Int.castRingHom (ZMod 19)) (R75Phi19E04 A B C D E F G H I)
  rw [← Matrix.map_mul, ← Matrix.map_mul]
  simp only [Matrix.map_apply]
  rw [h]
  change (((R75Phi19P * R75Phi19T A B C D E F G H I) 0 4 + 19 * R75Phi19Q A B C D E F G H I 0 4 : ℤ) : ZMod 19) = (((R75Phi19P * R75Phi19T A B C D E F G H I) 0 4 : ℤ) : ZMod 19)
  push_cast
  rw [show (19 : ZMod 19) = 0 by decide]
  simp

theorem R75Phi19C05 : ∀ A B C D E F G H I : ℤ, ((R75Phi19M A B C D E F G H I).map (Int.castRingHom (ZMod 19)) * R75Phi19P.map (Int.castRingHom (ZMod 19))) 0 5 = (R75Phi19P.map (Int.castRingHom (ZMod 19)) * (R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 0 5 := by
  intro A B C D E F G H I
  have h := congrArg (Int.castRingHom (ZMod 19)) (R75Phi19E05 A B C D E F G H I)
  rw [← Matrix.map_mul, ← Matrix.map_mul]
  simp only [Matrix.map_apply]
  rw [h]
  change (((R75Phi19P * R75Phi19T A B C D E F G H I) 0 5 + 19 * R75Phi19Q A B C D E F G H I 0 5 : ℤ) : ZMod 19) = (((R75Phi19P * R75Phi19T A B C D E F G H I) 0 5 : ℤ) : ZMod 19)
  push_cast
  rw [show (19 : ZMod 19) = 0 by decide]
  simp

theorem R75Phi19C06 : ∀ A B C D E F G H I : ℤ, ((R75Phi19M A B C D E F G H I).map (Int.castRingHom (ZMod 19)) * R75Phi19P.map (Int.castRingHom (ZMod 19))) 0 6 = (R75Phi19P.map (Int.castRingHom (ZMod 19)) * (R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 0 6 := by
  intro A B C D E F G H I
  have h := congrArg (Int.castRingHom (ZMod 19)) (R75Phi19E06 A B C D E F G H I)
  rw [← Matrix.map_mul, ← Matrix.map_mul]
  simp only [Matrix.map_apply]
  rw [h]
  change (((R75Phi19P * R75Phi19T A B C D E F G H I) 0 6 + 19 * R75Phi19Q A B C D E F G H I 0 6 : ℤ) : ZMod 19) = (((R75Phi19P * R75Phi19T A B C D E F G H I) 0 6 : ℤ) : ZMod 19)
  push_cast
  rw [show (19 : ZMod 19) = 0 by decide]
  simp

theorem R75Phi19C07 : ∀ A B C D E F G H I : ℤ, ((R75Phi19M A B C D E F G H I).map (Int.castRingHom (ZMod 19)) * R75Phi19P.map (Int.castRingHom (ZMod 19))) 0 7 = (R75Phi19P.map (Int.castRingHom (ZMod 19)) * (R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 0 7 := by
  intro A B C D E F G H I
  have h := congrArg (Int.castRingHom (ZMod 19)) (R75Phi19E07 A B C D E F G H I)
  rw [← Matrix.map_mul, ← Matrix.map_mul]
  simp only [Matrix.map_apply]
  rw [h]
  change (((R75Phi19P * R75Phi19T A B C D E F G H I) 0 7 + 19 * R75Phi19Q A B C D E F G H I 0 7 : ℤ) : ZMod 19) = (((R75Phi19P * R75Phi19T A B C D E F G H I) 0 7 : ℤ) : ZMod 19)
  push_cast
  rw [show (19 : ZMod 19) = 0 by decide]
  simp

theorem R75Phi19C08 : ∀ A B C D E F G H I : ℤ, ((R75Phi19M A B C D E F G H I).map (Int.castRingHom (ZMod 19)) * R75Phi19P.map (Int.castRingHom (ZMod 19))) 0 8 = (R75Phi19P.map (Int.castRingHom (ZMod 19)) * (R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 0 8 := by
  intro A B C D E F G H I
  have h := congrArg (Int.castRingHom (ZMod 19)) (R75Phi19E08 A B C D E F G H I)
  rw [← Matrix.map_mul, ← Matrix.map_mul]
  simp only [Matrix.map_apply]
  rw [h]
  change (((R75Phi19P * R75Phi19T A B C D E F G H I) 0 8 + 19 * R75Phi19Q A B C D E F G H I 0 8 : ℤ) : ZMod 19) = (((R75Phi19P * R75Phi19T A B C D E F G H I) 0 8 : ℤ) : ZMod 19)
  push_cast
  rw [show (19 : ZMod 19) = 0 by decide]
  simp

theorem R75Phi19C10 : ∀ A B C D E F G H I : ℤ, ((R75Phi19M A B C D E F G H I).map (Int.castRingHom (ZMod 19)) * R75Phi19P.map (Int.castRingHom (ZMod 19))) 1 0 = (R75Phi19P.map (Int.castRingHom (ZMod 19)) * (R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 1 0 := by
  intro A B C D E F G H I
  have h := congrArg (Int.castRingHom (ZMod 19)) (R75Phi19E10 A B C D E F G H I)
  rw [← Matrix.map_mul, ← Matrix.map_mul]
  simp only [Matrix.map_apply]
  rw [h]
  change (((R75Phi19P * R75Phi19T A B C D E F G H I) 1 0 + 19 * R75Phi19Q A B C D E F G H I 1 0 : ℤ) : ZMod 19) = (((R75Phi19P * R75Phi19T A B C D E F G H I) 1 0 : ℤ) : ZMod 19)
  push_cast
  rw [show (19 : ZMod 19) = 0 by decide]
  simp

theorem R75Phi19C11 : ∀ A B C D E F G H I : ℤ, ((R75Phi19M A B C D E F G H I).map (Int.castRingHom (ZMod 19)) * R75Phi19P.map (Int.castRingHom (ZMod 19))) 1 1 = (R75Phi19P.map (Int.castRingHom (ZMod 19)) * (R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 1 1 := by
  intro A B C D E F G H I
  have h := congrArg (Int.castRingHom (ZMod 19)) (R75Phi19E11 A B C D E F G H I)
  rw [← Matrix.map_mul, ← Matrix.map_mul]
  simp only [Matrix.map_apply]
  rw [h]
  change (((R75Phi19P * R75Phi19T A B C D E F G H I) 1 1 + 19 * R75Phi19Q A B C D E F G H I 1 1 : ℤ) : ZMod 19) = (((R75Phi19P * R75Phi19T A B C D E F G H I) 1 1 : ℤ) : ZMod 19)
  push_cast
  rw [show (19 : ZMod 19) = 0 by decide]
  simp

theorem R75Phi19C12 : ∀ A B C D E F G H I : ℤ, ((R75Phi19M A B C D E F G H I).map (Int.castRingHom (ZMod 19)) * R75Phi19P.map (Int.castRingHom (ZMod 19))) 1 2 = (R75Phi19P.map (Int.castRingHom (ZMod 19)) * (R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 1 2 := by
  intro A B C D E F G H I
  have h := congrArg (Int.castRingHom (ZMod 19)) (R75Phi19E12 A B C D E F G H I)
  rw [← Matrix.map_mul, ← Matrix.map_mul]
  simp only [Matrix.map_apply]
  rw [h]
  change (((R75Phi19P * R75Phi19T A B C D E F G H I) 1 2 + 19 * R75Phi19Q A B C D E F G H I 1 2 : ℤ) : ZMod 19) = (((R75Phi19P * R75Phi19T A B C D E F G H I) 1 2 : ℤ) : ZMod 19)
  push_cast
  rw [show (19 : ZMod 19) = 0 by decide]
  simp

theorem R75Phi19C13 : ∀ A B C D E F G H I : ℤ, ((R75Phi19M A B C D E F G H I).map (Int.castRingHom (ZMod 19)) * R75Phi19P.map (Int.castRingHom (ZMod 19))) 1 3 = (R75Phi19P.map (Int.castRingHom (ZMod 19)) * (R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 1 3 := by
  intro A B C D E F G H I
  have h := congrArg (Int.castRingHom (ZMod 19)) (R75Phi19E13 A B C D E F G H I)
  rw [← Matrix.map_mul, ← Matrix.map_mul]
  simp only [Matrix.map_apply]
  rw [h]
  change (((R75Phi19P * R75Phi19T A B C D E F G H I) 1 3 + 19 * R75Phi19Q A B C D E F G H I 1 3 : ℤ) : ZMod 19) = (((R75Phi19P * R75Phi19T A B C D E F G H I) 1 3 : ℤ) : ZMod 19)
  push_cast
  rw [show (19 : ZMod 19) = 0 by decide]
  simp

theorem R75Phi19C14 : ∀ A B C D E F G H I : ℤ, ((R75Phi19M A B C D E F G H I).map (Int.castRingHom (ZMod 19)) * R75Phi19P.map (Int.castRingHom (ZMod 19))) 1 4 = (R75Phi19P.map (Int.castRingHom (ZMod 19)) * (R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 1 4 := by
  intro A B C D E F G H I
  have h := congrArg (Int.castRingHom (ZMod 19)) (R75Phi19E14 A B C D E F G H I)
  rw [← Matrix.map_mul, ← Matrix.map_mul]
  simp only [Matrix.map_apply]
  rw [h]
  change (((R75Phi19P * R75Phi19T A B C D E F G H I) 1 4 + 19 * R75Phi19Q A B C D E F G H I 1 4 : ℤ) : ZMod 19) = (((R75Phi19P * R75Phi19T A B C D E F G H I) 1 4 : ℤ) : ZMod 19)
  push_cast
  rw [show (19 : ZMod 19) = 0 by decide]
  simp

theorem R75Phi19C15 : ∀ A B C D E F G H I : ℤ, ((R75Phi19M A B C D E F G H I).map (Int.castRingHom (ZMod 19)) * R75Phi19P.map (Int.castRingHom (ZMod 19))) 1 5 = (R75Phi19P.map (Int.castRingHom (ZMod 19)) * (R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 1 5 := by
  intro A B C D E F G H I
  have h := congrArg (Int.castRingHom (ZMod 19)) (R75Phi19E15 A B C D E F G H I)
  rw [← Matrix.map_mul, ← Matrix.map_mul]
  simp only [Matrix.map_apply]
  rw [h]
  change (((R75Phi19P * R75Phi19T A B C D E F G H I) 1 5 + 19 * R75Phi19Q A B C D E F G H I 1 5 : ℤ) : ZMod 19) = (((R75Phi19P * R75Phi19T A B C D E F G H I) 1 5 : ℤ) : ZMod 19)
  push_cast
  rw [show (19 : ZMod 19) = 0 by decide]
  simp

theorem R75Phi19C16 : ∀ A B C D E F G H I : ℤ, ((R75Phi19M A B C D E F G H I).map (Int.castRingHom (ZMod 19)) * R75Phi19P.map (Int.castRingHom (ZMod 19))) 1 6 = (R75Phi19P.map (Int.castRingHom (ZMod 19)) * (R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 1 6 := by
  intro A B C D E F G H I
  have h := congrArg (Int.castRingHom (ZMod 19)) (R75Phi19E16 A B C D E F G H I)
  rw [← Matrix.map_mul, ← Matrix.map_mul]
  simp only [Matrix.map_apply]
  rw [h]
  change (((R75Phi19P * R75Phi19T A B C D E F G H I) 1 6 + 19 * R75Phi19Q A B C D E F G H I 1 6 : ℤ) : ZMod 19) = (((R75Phi19P * R75Phi19T A B C D E F G H I) 1 6 : ℤ) : ZMod 19)
  push_cast
  rw [show (19 : ZMod 19) = 0 by decide]
  simp

theorem R75Phi19C17 : ∀ A B C D E F G H I : ℤ, ((R75Phi19M A B C D E F G H I).map (Int.castRingHom (ZMod 19)) * R75Phi19P.map (Int.castRingHom (ZMod 19))) 1 7 = (R75Phi19P.map (Int.castRingHom (ZMod 19)) * (R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 1 7 := by
  intro A B C D E F G H I
  have h := congrArg (Int.castRingHom (ZMod 19)) (R75Phi19E17 A B C D E F G H I)
  rw [← Matrix.map_mul, ← Matrix.map_mul]
  simp only [Matrix.map_apply]
  rw [h]
  change (((R75Phi19P * R75Phi19T A B C D E F G H I) 1 7 + 19 * R75Phi19Q A B C D E F G H I 1 7 : ℤ) : ZMod 19) = (((R75Phi19P * R75Phi19T A B C D E F G H I) 1 7 : ℤ) : ZMod 19)
  push_cast
  rw [show (19 : ZMod 19) = 0 by decide]
  simp

theorem R75Phi19C18 : ∀ A B C D E F G H I : ℤ, ((R75Phi19M A B C D E F G H I).map (Int.castRingHom (ZMod 19)) * R75Phi19P.map (Int.castRingHom (ZMod 19))) 1 8 = (R75Phi19P.map (Int.castRingHom (ZMod 19)) * (R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 1 8 := by
  intro A B C D E F G H I
  have h := congrArg (Int.castRingHom (ZMod 19)) (R75Phi19E18 A B C D E F G H I)
  rw [← Matrix.map_mul, ← Matrix.map_mul]
  simp only [Matrix.map_apply]
  rw [h]
  change (((R75Phi19P * R75Phi19T A B C D E F G H I) 1 8 + 19 * R75Phi19Q A B C D E F G H I 1 8 : ℤ) : ZMod 19) = (((R75Phi19P * R75Phi19T A B C D E F G H I) 1 8 : ℤ) : ZMod 19)
  push_cast
  rw [show (19 : ZMod 19) = 0 by decide]
  simp

theorem R75Phi19C20 : ∀ A B C D E F G H I : ℤ, ((R75Phi19M A B C D E F G H I).map (Int.castRingHom (ZMod 19)) * R75Phi19P.map (Int.castRingHom (ZMod 19))) 2 0 = (R75Phi19P.map (Int.castRingHom (ZMod 19)) * (R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 2 0 := by
  intro A B C D E F G H I
  have h := congrArg (Int.castRingHom (ZMod 19)) (R75Phi19E20 A B C D E F G H I)
  rw [← Matrix.map_mul, ← Matrix.map_mul]
  simp only [Matrix.map_apply]
  rw [h]
  change (((R75Phi19P * R75Phi19T A B C D E F G H I) 2 0 + 19 * R75Phi19Q A B C D E F G H I 2 0 : ℤ) : ZMod 19) = (((R75Phi19P * R75Phi19T A B C D E F G H I) 2 0 : ℤ) : ZMod 19)
  push_cast
  rw [show (19 : ZMod 19) = 0 by decide]
  simp

theorem R75Phi19C21 : ∀ A B C D E F G H I : ℤ, ((R75Phi19M A B C D E F G H I).map (Int.castRingHom (ZMod 19)) * R75Phi19P.map (Int.castRingHom (ZMod 19))) 2 1 = (R75Phi19P.map (Int.castRingHom (ZMod 19)) * (R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 2 1 := by
  intro A B C D E F G H I
  have h := congrArg (Int.castRingHom (ZMod 19)) (R75Phi19E21 A B C D E F G H I)
  rw [← Matrix.map_mul, ← Matrix.map_mul]
  simp only [Matrix.map_apply]
  rw [h]
  change (((R75Phi19P * R75Phi19T A B C D E F G H I) 2 1 + 19 * R75Phi19Q A B C D E F G H I 2 1 : ℤ) : ZMod 19) = (((R75Phi19P * R75Phi19T A B C D E F G H I) 2 1 : ℤ) : ZMod 19)
  push_cast
  rw [show (19 : ZMod 19) = 0 by decide]
  simp

theorem R75Phi19C22 : ∀ A B C D E F G H I : ℤ, ((R75Phi19M A B C D E F G H I).map (Int.castRingHom (ZMod 19)) * R75Phi19P.map (Int.castRingHom (ZMod 19))) 2 2 = (R75Phi19P.map (Int.castRingHom (ZMod 19)) * (R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 2 2 := by
  intro A B C D E F G H I
  have h := congrArg (Int.castRingHom (ZMod 19)) (R75Phi19E22 A B C D E F G H I)
  rw [← Matrix.map_mul, ← Matrix.map_mul]
  simp only [Matrix.map_apply]
  rw [h]
  change (((R75Phi19P * R75Phi19T A B C D E F G H I) 2 2 + 19 * R75Phi19Q A B C D E F G H I 2 2 : ℤ) : ZMod 19) = (((R75Phi19P * R75Phi19T A B C D E F G H I) 2 2 : ℤ) : ZMod 19)
  push_cast
  rw [show (19 : ZMod 19) = 0 by decide]
  simp

theorem R75Phi19C23 : ∀ A B C D E F G H I : ℤ, ((R75Phi19M A B C D E F G H I).map (Int.castRingHom (ZMod 19)) * R75Phi19P.map (Int.castRingHom (ZMod 19))) 2 3 = (R75Phi19P.map (Int.castRingHom (ZMod 19)) * (R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 2 3 := by
  intro A B C D E F G H I
  have h := congrArg (Int.castRingHom (ZMod 19)) (R75Phi19E23 A B C D E F G H I)
  rw [← Matrix.map_mul, ← Matrix.map_mul]
  simp only [Matrix.map_apply]
  rw [h]
  change (((R75Phi19P * R75Phi19T A B C D E F G H I) 2 3 + 19 * R75Phi19Q A B C D E F G H I 2 3 : ℤ) : ZMod 19) = (((R75Phi19P * R75Phi19T A B C D E F G H I) 2 3 : ℤ) : ZMod 19)
  push_cast
  rw [show (19 : ZMod 19) = 0 by decide]
  simp

theorem R75Phi19C24 : ∀ A B C D E F G H I : ℤ, ((R75Phi19M A B C D E F G H I).map (Int.castRingHom (ZMod 19)) * R75Phi19P.map (Int.castRingHom (ZMod 19))) 2 4 = (R75Phi19P.map (Int.castRingHom (ZMod 19)) * (R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 2 4 := by
  intro A B C D E F G H I
  have h := congrArg (Int.castRingHom (ZMod 19)) (R75Phi19E24 A B C D E F G H I)
  rw [← Matrix.map_mul, ← Matrix.map_mul]
  simp only [Matrix.map_apply]
  rw [h]
  change (((R75Phi19P * R75Phi19T A B C D E F G H I) 2 4 + 19 * R75Phi19Q A B C D E F G H I 2 4 : ℤ) : ZMod 19) = (((R75Phi19P * R75Phi19T A B C D E F G H I) 2 4 : ℤ) : ZMod 19)
  push_cast
  rw [show (19 : ZMod 19) = 0 by decide]
  simp

theorem R75Phi19C25 : ∀ A B C D E F G H I : ℤ, ((R75Phi19M A B C D E F G H I).map (Int.castRingHom (ZMod 19)) * R75Phi19P.map (Int.castRingHom (ZMod 19))) 2 5 = (R75Phi19P.map (Int.castRingHom (ZMod 19)) * (R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 2 5 := by
  intro A B C D E F G H I
  have h := congrArg (Int.castRingHom (ZMod 19)) (R75Phi19E25 A B C D E F G H I)
  rw [← Matrix.map_mul, ← Matrix.map_mul]
  simp only [Matrix.map_apply]
  rw [h]
  change (((R75Phi19P * R75Phi19T A B C D E F G H I) 2 5 + 19 * R75Phi19Q A B C D E F G H I 2 5 : ℤ) : ZMod 19) = (((R75Phi19P * R75Phi19T A B C D E F G H I) 2 5 : ℤ) : ZMod 19)
  push_cast
  rw [show (19 : ZMod 19) = 0 by decide]
  simp

theorem R75Phi19C26 : ∀ A B C D E F G H I : ℤ, ((R75Phi19M A B C D E F G H I).map (Int.castRingHom (ZMod 19)) * R75Phi19P.map (Int.castRingHom (ZMod 19))) 2 6 = (R75Phi19P.map (Int.castRingHom (ZMod 19)) * (R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 2 6 := by
  intro A B C D E F G H I
  have h := congrArg (Int.castRingHom (ZMod 19)) (R75Phi19E26 A B C D E F G H I)
  rw [← Matrix.map_mul, ← Matrix.map_mul]
  simp only [Matrix.map_apply]
  rw [h]
  change (((R75Phi19P * R75Phi19T A B C D E F G H I) 2 6 + 19 * R75Phi19Q A B C D E F G H I 2 6 : ℤ) : ZMod 19) = (((R75Phi19P * R75Phi19T A B C D E F G H I) 2 6 : ℤ) : ZMod 19)
  push_cast
  rw [show (19 : ZMod 19) = 0 by decide]
  simp

theorem R75Phi19C27 : ∀ A B C D E F G H I : ℤ, ((R75Phi19M A B C D E F G H I).map (Int.castRingHom (ZMod 19)) * R75Phi19P.map (Int.castRingHom (ZMod 19))) 2 7 = (R75Phi19P.map (Int.castRingHom (ZMod 19)) * (R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 2 7 := by
  intro A B C D E F G H I
  have h := congrArg (Int.castRingHom (ZMod 19)) (R75Phi19E27 A B C D E F G H I)
  rw [← Matrix.map_mul, ← Matrix.map_mul]
  simp only [Matrix.map_apply]
  rw [h]
  change (((R75Phi19P * R75Phi19T A B C D E F G H I) 2 7 + 19 * R75Phi19Q A B C D E F G H I 2 7 : ℤ) : ZMod 19) = (((R75Phi19P * R75Phi19T A B C D E F G H I) 2 7 : ℤ) : ZMod 19)
  push_cast
  rw [show (19 : ZMod 19) = 0 by decide]
  simp

theorem R75Phi19C28 : ∀ A B C D E F G H I : ℤ, ((R75Phi19M A B C D E F G H I).map (Int.castRingHom (ZMod 19)) * R75Phi19P.map (Int.castRingHom (ZMod 19))) 2 8 = (R75Phi19P.map (Int.castRingHom (ZMod 19)) * (R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 2 8 := by
  intro A B C D E F G H I
  have h := congrArg (Int.castRingHom (ZMod 19)) (R75Phi19E28 A B C D E F G H I)
  rw [← Matrix.map_mul, ← Matrix.map_mul]
  simp only [Matrix.map_apply]
  rw [h]
  change (((R75Phi19P * R75Phi19T A B C D E F G H I) 2 8 + 19 * R75Phi19Q A B C D E F G H I 2 8 : ℤ) : ZMod 19) = (((R75Phi19P * R75Phi19T A B C D E F G H I) 2 8 : ℤ) : ZMod 19)
  push_cast
  rw [show (19 : ZMod 19) = 0 by decide]
  simp

theorem R75Phi19C30 : ∀ A B C D E F G H I : ℤ, ((R75Phi19M A B C D E F G H I).map (Int.castRingHom (ZMod 19)) * R75Phi19P.map (Int.castRingHom (ZMod 19))) 3 0 = (R75Phi19P.map (Int.castRingHom (ZMod 19)) * (R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 3 0 := by
  intro A B C D E F G H I
  have h := congrArg (Int.castRingHom (ZMod 19)) (R75Phi19E30 A B C D E F G H I)
  rw [← Matrix.map_mul, ← Matrix.map_mul]
  simp only [Matrix.map_apply]
  rw [h]
  change (((R75Phi19P * R75Phi19T A B C D E F G H I) 3 0 + 19 * R75Phi19Q A B C D E F G H I 3 0 : ℤ) : ZMod 19) = (((R75Phi19P * R75Phi19T A B C D E F G H I) 3 0 : ℤ) : ZMod 19)
  push_cast
  rw [show (19 : ZMod 19) = 0 by decide]
  simp

theorem R75Phi19C31 : ∀ A B C D E F G H I : ℤ, ((R75Phi19M A B C D E F G H I).map (Int.castRingHom (ZMod 19)) * R75Phi19P.map (Int.castRingHom (ZMod 19))) 3 1 = (R75Phi19P.map (Int.castRingHom (ZMod 19)) * (R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 3 1 := by
  intro A B C D E F G H I
  have h := congrArg (Int.castRingHom (ZMod 19)) (R75Phi19E31 A B C D E F G H I)
  rw [← Matrix.map_mul, ← Matrix.map_mul]
  simp only [Matrix.map_apply]
  rw [h]
  change (((R75Phi19P * R75Phi19T A B C D E F G H I) 3 1 + 19 * R75Phi19Q A B C D E F G H I 3 1 : ℤ) : ZMod 19) = (((R75Phi19P * R75Phi19T A B C D E F G H I) 3 1 : ℤ) : ZMod 19)
  push_cast
  rw [show (19 : ZMod 19) = 0 by decide]
  simp

theorem R75Phi19C32 : ∀ A B C D E F G H I : ℤ, ((R75Phi19M A B C D E F G H I).map (Int.castRingHom (ZMod 19)) * R75Phi19P.map (Int.castRingHom (ZMod 19))) 3 2 = (R75Phi19P.map (Int.castRingHom (ZMod 19)) * (R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 3 2 := by
  intro A B C D E F G H I
  have h := congrArg (Int.castRingHom (ZMod 19)) (R75Phi19E32 A B C D E F G H I)
  rw [← Matrix.map_mul, ← Matrix.map_mul]
  simp only [Matrix.map_apply]
  rw [h]
  change (((R75Phi19P * R75Phi19T A B C D E F G H I) 3 2 + 19 * R75Phi19Q A B C D E F G H I 3 2 : ℤ) : ZMod 19) = (((R75Phi19P * R75Phi19T A B C D E F G H I) 3 2 : ℤ) : ZMod 19)
  push_cast
  rw [show (19 : ZMod 19) = 0 by decide]
  simp

theorem R75Phi19C33 : ∀ A B C D E F G H I : ℤ, ((R75Phi19M A B C D E F G H I).map (Int.castRingHom (ZMod 19)) * R75Phi19P.map (Int.castRingHom (ZMod 19))) 3 3 = (R75Phi19P.map (Int.castRingHom (ZMod 19)) * (R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 3 3 := by
  intro A B C D E F G H I
  have h := congrArg (Int.castRingHom (ZMod 19)) (R75Phi19E33 A B C D E F G H I)
  rw [← Matrix.map_mul, ← Matrix.map_mul]
  simp only [Matrix.map_apply]
  rw [h]
  change (((R75Phi19P * R75Phi19T A B C D E F G H I) 3 3 + 19 * R75Phi19Q A B C D E F G H I 3 3 : ℤ) : ZMod 19) = (((R75Phi19P * R75Phi19T A B C D E F G H I) 3 3 : ℤ) : ZMod 19)
  push_cast
  rw [show (19 : ZMod 19) = 0 by decide]
  simp

theorem R75Phi19C34 : ∀ A B C D E F G H I : ℤ, ((R75Phi19M A B C D E F G H I).map (Int.castRingHom (ZMod 19)) * R75Phi19P.map (Int.castRingHom (ZMod 19))) 3 4 = (R75Phi19P.map (Int.castRingHom (ZMod 19)) * (R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 3 4 := by
  intro A B C D E F G H I
  have h := congrArg (Int.castRingHom (ZMod 19)) (R75Phi19E34 A B C D E F G H I)
  rw [← Matrix.map_mul, ← Matrix.map_mul]
  simp only [Matrix.map_apply]
  rw [h]
  change (((R75Phi19P * R75Phi19T A B C D E F G H I) 3 4 + 19 * R75Phi19Q A B C D E F G H I 3 4 : ℤ) : ZMod 19) = (((R75Phi19P * R75Phi19T A B C D E F G H I) 3 4 : ℤ) : ZMod 19)
  push_cast
  rw [show (19 : ZMod 19) = 0 by decide]
  simp

theorem R75Phi19C35 : ∀ A B C D E F G H I : ℤ, ((R75Phi19M A B C D E F G H I).map (Int.castRingHom (ZMod 19)) * R75Phi19P.map (Int.castRingHom (ZMod 19))) 3 5 = (R75Phi19P.map (Int.castRingHom (ZMod 19)) * (R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 3 5 := by
  intro A B C D E F G H I
  have h := congrArg (Int.castRingHom (ZMod 19)) (R75Phi19E35 A B C D E F G H I)
  rw [← Matrix.map_mul, ← Matrix.map_mul]
  simp only [Matrix.map_apply]
  rw [h]
  change (((R75Phi19P * R75Phi19T A B C D E F G H I) 3 5 + 19 * R75Phi19Q A B C D E F G H I 3 5 : ℤ) : ZMod 19) = (((R75Phi19P * R75Phi19T A B C D E F G H I) 3 5 : ℤ) : ZMod 19)
  push_cast
  rw [show (19 : ZMod 19) = 0 by decide]
  simp

theorem R75Phi19C36 : ∀ A B C D E F G H I : ℤ, ((R75Phi19M A B C D E F G H I).map (Int.castRingHom (ZMod 19)) * R75Phi19P.map (Int.castRingHom (ZMod 19))) 3 6 = (R75Phi19P.map (Int.castRingHom (ZMod 19)) * (R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 3 6 := by
  intro A B C D E F G H I
  have h := congrArg (Int.castRingHom (ZMod 19)) (R75Phi19E36 A B C D E F G H I)
  rw [← Matrix.map_mul, ← Matrix.map_mul]
  simp only [Matrix.map_apply]
  rw [h]
  change (((R75Phi19P * R75Phi19T A B C D E F G H I) 3 6 + 19 * R75Phi19Q A B C D E F G H I 3 6 : ℤ) : ZMod 19) = (((R75Phi19P * R75Phi19T A B C D E F G H I) 3 6 : ℤ) : ZMod 19)
  push_cast
  rw [show (19 : ZMod 19) = 0 by decide]
  simp

theorem R75Phi19C37 : ∀ A B C D E F G H I : ℤ, ((R75Phi19M A B C D E F G H I).map (Int.castRingHom (ZMod 19)) * R75Phi19P.map (Int.castRingHom (ZMod 19))) 3 7 = (R75Phi19P.map (Int.castRingHom (ZMod 19)) * (R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 3 7 := by
  intro A B C D E F G H I
  have h := congrArg (Int.castRingHom (ZMod 19)) (R75Phi19E37 A B C D E F G H I)
  rw [← Matrix.map_mul, ← Matrix.map_mul]
  simp only [Matrix.map_apply]
  rw [h]
  change (((R75Phi19P * R75Phi19T A B C D E F G H I) 3 7 + 19 * R75Phi19Q A B C D E F G H I 3 7 : ℤ) : ZMod 19) = (((R75Phi19P * R75Phi19T A B C D E F G H I) 3 7 : ℤ) : ZMod 19)
  push_cast
  rw [show (19 : ZMod 19) = 0 by decide]
  simp

theorem R75Phi19C38 : ∀ A B C D E F G H I : ℤ, ((R75Phi19M A B C D E F G H I).map (Int.castRingHom (ZMod 19)) * R75Phi19P.map (Int.castRingHom (ZMod 19))) 3 8 = (R75Phi19P.map (Int.castRingHom (ZMod 19)) * (R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 3 8 := by
  intro A B C D E F G H I
  have h := congrArg (Int.castRingHom (ZMod 19)) (R75Phi19E38 A B C D E F G H I)
  rw [← Matrix.map_mul, ← Matrix.map_mul]
  simp only [Matrix.map_apply]
  rw [h]
  change (((R75Phi19P * R75Phi19T A B C D E F G H I) 3 8 + 19 * R75Phi19Q A B C D E F G H I 3 8 : ℤ) : ZMod 19) = (((R75Phi19P * R75Phi19T A B C D E F G H I) 3 8 : ℤ) : ZMod 19)
  push_cast
  rw [show (19 : ZMod 19) = 0 by decide]
  simp

theorem R75Phi19C40 : ∀ A B C D E F G H I : ℤ, ((R75Phi19M A B C D E F G H I).map (Int.castRingHom (ZMod 19)) * R75Phi19P.map (Int.castRingHom (ZMod 19))) 4 0 = (R75Phi19P.map (Int.castRingHom (ZMod 19)) * (R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 4 0 := by
  intro A B C D E F G H I
  have h := congrArg (Int.castRingHom (ZMod 19)) (R75Phi19E40 A B C D E F G H I)
  rw [← Matrix.map_mul, ← Matrix.map_mul]
  simp only [Matrix.map_apply]
  rw [h]
  change (((R75Phi19P * R75Phi19T A B C D E F G H I) 4 0 + 19 * R75Phi19Q A B C D E F G H I 4 0 : ℤ) : ZMod 19) = (((R75Phi19P * R75Phi19T A B C D E F G H I) 4 0 : ℤ) : ZMod 19)
  push_cast
  rw [show (19 : ZMod 19) = 0 by decide]
  simp

theorem R75Phi19C41 : ∀ A B C D E F G H I : ℤ, ((R75Phi19M A B C D E F G H I).map (Int.castRingHom (ZMod 19)) * R75Phi19P.map (Int.castRingHom (ZMod 19))) 4 1 = (R75Phi19P.map (Int.castRingHom (ZMod 19)) * (R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 4 1 := by
  intro A B C D E F G H I
  have h := congrArg (Int.castRingHom (ZMod 19)) (R75Phi19E41 A B C D E F G H I)
  rw [← Matrix.map_mul, ← Matrix.map_mul]
  simp only [Matrix.map_apply]
  rw [h]
  change (((R75Phi19P * R75Phi19T A B C D E F G H I) 4 1 + 19 * R75Phi19Q A B C D E F G H I 4 1 : ℤ) : ZMod 19) = (((R75Phi19P * R75Phi19T A B C D E F G H I) 4 1 : ℤ) : ZMod 19)
  push_cast
  rw [show (19 : ZMod 19) = 0 by decide]
  simp

theorem R75Phi19C42 : ∀ A B C D E F G H I : ℤ, ((R75Phi19M A B C D E F G H I).map (Int.castRingHom (ZMod 19)) * R75Phi19P.map (Int.castRingHom (ZMod 19))) 4 2 = (R75Phi19P.map (Int.castRingHom (ZMod 19)) * (R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 4 2 := by
  intro A B C D E F G H I
  have h := congrArg (Int.castRingHom (ZMod 19)) (R75Phi19E42 A B C D E F G H I)
  rw [← Matrix.map_mul, ← Matrix.map_mul]
  simp only [Matrix.map_apply]
  rw [h]
  change (((R75Phi19P * R75Phi19T A B C D E F G H I) 4 2 + 19 * R75Phi19Q A B C D E F G H I 4 2 : ℤ) : ZMod 19) = (((R75Phi19P * R75Phi19T A B C D E F G H I) 4 2 : ℤ) : ZMod 19)
  push_cast
  rw [show (19 : ZMod 19) = 0 by decide]
  simp

theorem R75Phi19C43 : ∀ A B C D E F G H I : ℤ, ((R75Phi19M A B C D E F G H I).map (Int.castRingHom (ZMod 19)) * R75Phi19P.map (Int.castRingHom (ZMod 19))) 4 3 = (R75Phi19P.map (Int.castRingHom (ZMod 19)) * (R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 4 3 := by
  intro A B C D E F G H I
  have h := congrArg (Int.castRingHom (ZMod 19)) (R75Phi19E43 A B C D E F G H I)
  rw [← Matrix.map_mul, ← Matrix.map_mul]
  simp only [Matrix.map_apply]
  rw [h]
  change (((R75Phi19P * R75Phi19T A B C D E F G H I) 4 3 + 19 * R75Phi19Q A B C D E F G H I 4 3 : ℤ) : ZMod 19) = (((R75Phi19P * R75Phi19T A B C D E F G H I) 4 3 : ℤ) : ZMod 19)
  push_cast
  rw [show (19 : ZMod 19) = 0 by decide]
  simp

theorem R75Phi19C44 : ∀ A B C D E F G H I : ℤ, ((R75Phi19M A B C D E F G H I).map (Int.castRingHom (ZMod 19)) * R75Phi19P.map (Int.castRingHom (ZMod 19))) 4 4 = (R75Phi19P.map (Int.castRingHom (ZMod 19)) * (R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 4 4 := by
  intro A B C D E F G H I
  have h := congrArg (Int.castRingHom (ZMod 19)) (R75Phi19E44 A B C D E F G H I)
  rw [← Matrix.map_mul, ← Matrix.map_mul]
  simp only [Matrix.map_apply]
  rw [h]
  change (((R75Phi19P * R75Phi19T A B C D E F G H I) 4 4 + 19 * R75Phi19Q A B C D E F G H I 4 4 : ℤ) : ZMod 19) = (((R75Phi19P * R75Phi19T A B C D E F G H I) 4 4 : ℤ) : ZMod 19)
  push_cast
  rw [show (19 : ZMod 19) = 0 by decide]
  simp

theorem R75Phi19C45 : ∀ A B C D E F G H I : ℤ, ((R75Phi19M A B C D E F G H I).map (Int.castRingHom (ZMod 19)) * R75Phi19P.map (Int.castRingHom (ZMod 19))) 4 5 = (R75Phi19P.map (Int.castRingHom (ZMod 19)) * (R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 4 5 := by
  intro A B C D E F G H I
  have h := congrArg (Int.castRingHom (ZMod 19)) (R75Phi19E45 A B C D E F G H I)
  rw [← Matrix.map_mul, ← Matrix.map_mul]
  simp only [Matrix.map_apply]
  rw [h]
  change (((R75Phi19P * R75Phi19T A B C D E F G H I) 4 5 + 19 * R75Phi19Q A B C D E F G H I 4 5 : ℤ) : ZMod 19) = (((R75Phi19P * R75Phi19T A B C D E F G H I) 4 5 : ℤ) : ZMod 19)
  push_cast
  rw [show (19 : ZMod 19) = 0 by decide]
  simp

theorem R75Phi19C46 : ∀ A B C D E F G H I : ℤ, ((R75Phi19M A B C D E F G H I).map (Int.castRingHom (ZMod 19)) * R75Phi19P.map (Int.castRingHom (ZMod 19))) 4 6 = (R75Phi19P.map (Int.castRingHom (ZMod 19)) * (R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 4 6 := by
  intro A B C D E F G H I
  have h := congrArg (Int.castRingHom (ZMod 19)) (R75Phi19E46 A B C D E F G H I)
  rw [← Matrix.map_mul, ← Matrix.map_mul]
  simp only [Matrix.map_apply]
  rw [h]
  change (((R75Phi19P * R75Phi19T A B C D E F G H I) 4 6 + 19 * R75Phi19Q A B C D E F G H I 4 6 : ℤ) : ZMod 19) = (((R75Phi19P * R75Phi19T A B C D E F G H I) 4 6 : ℤ) : ZMod 19)
  push_cast
  rw [show (19 : ZMod 19) = 0 by decide]
  simp

theorem R75Phi19C47 : ∀ A B C D E F G H I : ℤ, ((R75Phi19M A B C D E F G H I).map (Int.castRingHom (ZMod 19)) * R75Phi19P.map (Int.castRingHom (ZMod 19))) 4 7 = (R75Phi19P.map (Int.castRingHom (ZMod 19)) * (R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 4 7 := by
  intro A B C D E F G H I
  have h := congrArg (Int.castRingHom (ZMod 19)) (R75Phi19E47 A B C D E F G H I)
  rw [← Matrix.map_mul, ← Matrix.map_mul]
  simp only [Matrix.map_apply]
  rw [h]
  change (((R75Phi19P * R75Phi19T A B C D E F G H I) 4 7 + 19 * R75Phi19Q A B C D E F G H I 4 7 : ℤ) : ZMod 19) = (((R75Phi19P * R75Phi19T A B C D E F G H I) 4 7 : ℤ) : ZMod 19)
  push_cast
  rw [show (19 : ZMod 19) = 0 by decide]
  simp

theorem R75Phi19C48 : ∀ A B C D E F G H I : ℤ, ((R75Phi19M A B C D E F G H I).map (Int.castRingHom (ZMod 19)) * R75Phi19P.map (Int.castRingHom (ZMod 19))) 4 8 = (R75Phi19P.map (Int.castRingHom (ZMod 19)) * (R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 4 8 := by
  intro A B C D E F G H I
  have h := congrArg (Int.castRingHom (ZMod 19)) (R75Phi19E48 A B C D E F G H I)
  rw [← Matrix.map_mul, ← Matrix.map_mul]
  simp only [Matrix.map_apply]
  rw [h]
  change (((R75Phi19P * R75Phi19T A B C D E F G H I) 4 8 + 19 * R75Phi19Q A B C D E F G H I 4 8 : ℤ) : ZMod 19) = (((R75Phi19P * R75Phi19T A B C D E F G H I) 4 8 : ℤ) : ZMod 19)
  push_cast
  rw [show (19 : ZMod 19) = 0 by decide]
  simp

theorem R75Phi19C50 : ∀ A B C D E F G H I : ℤ, ((R75Phi19M A B C D E F G H I).map (Int.castRingHom (ZMod 19)) * R75Phi19P.map (Int.castRingHom (ZMod 19))) 5 0 = (R75Phi19P.map (Int.castRingHom (ZMod 19)) * (R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 5 0 := by
  intro A B C D E F G H I
  have h := congrArg (Int.castRingHom (ZMod 19)) (R75Phi19E50 A B C D E F G H I)
  rw [← Matrix.map_mul, ← Matrix.map_mul]
  simp only [Matrix.map_apply]
  rw [h]
  change (((R75Phi19P * R75Phi19T A B C D E F G H I) 5 0 + 19 * R75Phi19Q A B C D E F G H I 5 0 : ℤ) : ZMod 19) = (((R75Phi19P * R75Phi19T A B C D E F G H I) 5 0 : ℤ) : ZMod 19)
  push_cast
  rw [show (19 : ZMod 19) = 0 by decide]
  simp

theorem R75Phi19C51 : ∀ A B C D E F G H I : ℤ, ((R75Phi19M A B C D E F G H I).map (Int.castRingHom (ZMod 19)) * R75Phi19P.map (Int.castRingHom (ZMod 19))) 5 1 = (R75Phi19P.map (Int.castRingHom (ZMod 19)) * (R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 5 1 := by
  intro A B C D E F G H I
  have h := congrArg (Int.castRingHom (ZMod 19)) (R75Phi19E51 A B C D E F G H I)
  rw [← Matrix.map_mul, ← Matrix.map_mul]
  simp only [Matrix.map_apply]
  rw [h]
  change (((R75Phi19P * R75Phi19T A B C D E F G H I) 5 1 + 19 * R75Phi19Q A B C D E F G H I 5 1 : ℤ) : ZMod 19) = (((R75Phi19P * R75Phi19T A B C D E F G H I) 5 1 : ℤ) : ZMod 19)
  push_cast
  rw [show (19 : ZMod 19) = 0 by decide]
  simp

theorem R75Phi19C52 : ∀ A B C D E F G H I : ℤ, ((R75Phi19M A B C D E F G H I).map (Int.castRingHom (ZMod 19)) * R75Phi19P.map (Int.castRingHom (ZMod 19))) 5 2 = (R75Phi19P.map (Int.castRingHom (ZMod 19)) * (R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 5 2 := by
  intro A B C D E F G H I
  have h := congrArg (Int.castRingHom (ZMod 19)) (R75Phi19E52 A B C D E F G H I)
  rw [← Matrix.map_mul, ← Matrix.map_mul]
  simp only [Matrix.map_apply]
  rw [h]
  change (((R75Phi19P * R75Phi19T A B C D E F G H I) 5 2 + 19 * R75Phi19Q A B C D E F G H I 5 2 : ℤ) : ZMod 19) = (((R75Phi19P * R75Phi19T A B C D E F G H I) 5 2 : ℤ) : ZMod 19)
  push_cast
  rw [show (19 : ZMod 19) = 0 by decide]
  simp

theorem R75Phi19C53 : ∀ A B C D E F G H I : ℤ, ((R75Phi19M A B C D E F G H I).map (Int.castRingHom (ZMod 19)) * R75Phi19P.map (Int.castRingHom (ZMod 19))) 5 3 = (R75Phi19P.map (Int.castRingHom (ZMod 19)) * (R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 5 3 := by
  intro A B C D E F G H I
  have h := congrArg (Int.castRingHom (ZMod 19)) (R75Phi19E53 A B C D E F G H I)
  rw [← Matrix.map_mul, ← Matrix.map_mul]
  simp only [Matrix.map_apply]
  rw [h]
  change (((R75Phi19P * R75Phi19T A B C D E F G H I) 5 3 + 19 * R75Phi19Q A B C D E F G H I 5 3 : ℤ) : ZMod 19) = (((R75Phi19P * R75Phi19T A B C D E F G H I) 5 3 : ℤ) : ZMod 19)
  push_cast
  rw [show (19 : ZMod 19) = 0 by decide]
  simp

theorem R75Phi19C54 : ∀ A B C D E F G H I : ℤ, ((R75Phi19M A B C D E F G H I).map (Int.castRingHom (ZMod 19)) * R75Phi19P.map (Int.castRingHom (ZMod 19))) 5 4 = (R75Phi19P.map (Int.castRingHom (ZMod 19)) * (R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 5 4 := by
  intro A B C D E F G H I
  have h := congrArg (Int.castRingHom (ZMod 19)) (R75Phi19E54 A B C D E F G H I)
  rw [← Matrix.map_mul, ← Matrix.map_mul]
  simp only [Matrix.map_apply]
  rw [h]
  change (((R75Phi19P * R75Phi19T A B C D E F G H I) 5 4 + 19 * R75Phi19Q A B C D E F G H I 5 4 : ℤ) : ZMod 19) = (((R75Phi19P * R75Phi19T A B C D E F G H I) 5 4 : ℤ) : ZMod 19)
  push_cast
  rw [show (19 : ZMod 19) = 0 by decide]
  simp

theorem R75Phi19C55 : ∀ A B C D E F G H I : ℤ, ((R75Phi19M A B C D E F G H I).map (Int.castRingHom (ZMod 19)) * R75Phi19P.map (Int.castRingHom (ZMod 19))) 5 5 = (R75Phi19P.map (Int.castRingHom (ZMod 19)) * (R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 5 5 := by
  intro A B C D E F G H I
  have h := congrArg (Int.castRingHom (ZMod 19)) (R75Phi19E55 A B C D E F G H I)
  rw [← Matrix.map_mul, ← Matrix.map_mul]
  simp only [Matrix.map_apply]
  rw [h]
  change (((R75Phi19P * R75Phi19T A B C D E F G H I) 5 5 + 19 * R75Phi19Q A B C D E F G H I 5 5 : ℤ) : ZMod 19) = (((R75Phi19P * R75Phi19T A B C D E F G H I) 5 5 : ℤ) : ZMod 19)
  push_cast
  rw [show (19 : ZMod 19) = 0 by decide]
  simp

theorem R75Phi19C56 : ∀ A B C D E F G H I : ℤ, ((R75Phi19M A B C D E F G H I).map (Int.castRingHom (ZMod 19)) * R75Phi19P.map (Int.castRingHom (ZMod 19))) 5 6 = (R75Phi19P.map (Int.castRingHom (ZMod 19)) * (R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 5 6 := by
  intro A B C D E F G H I
  have h := congrArg (Int.castRingHom (ZMod 19)) (R75Phi19E56 A B C D E F G H I)
  rw [← Matrix.map_mul, ← Matrix.map_mul]
  simp only [Matrix.map_apply]
  rw [h]
  change (((R75Phi19P * R75Phi19T A B C D E F G H I) 5 6 + 19 * R75Phi19Q A B C D E F G H I 5 6 : ℤ) : ZMod 19) = (((R75Phi19P * R75Phi19T A B C D E F G H I) 5 6 : ℤ) : ZMod 19)
  push_cast
  rw [show (19 : ZMod 19) = 0 by decide]
  simp

theorem R75Phi19C57 : ∀ A B C D E F G H I : ℤ, ((R75Phi19M A B C D E F G H I).map (Int.castRingHom (ZMod 19)) * R75Phi19P.map (Int.castRingHom (ZMod 19))) 5 7 = (R75Phi19P.map (Int.castRingHom (ZMod 19)) * (R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 5 7 := by
  intro A B C D E F G H I
  have h := congrArg (Int.castRingHom (ZMod 19)) (R75Phi19E57 A B C D E F G H I)
  rw [← Matrix.map_mul, ← Matrix.map_mul]
  simp only [Matrix.map_apply]
  rw [h]
  change (((R75Phi19P * R75Phi19T A B C D E F G H I) 5 7 + 19 * R75Phi19Q A B C D E F G H I 5 7 : ℤ) : ZMod 19) = (((R75Phi19P * R75Phi19T A B C D E F G H I) 5 7 : ℤ) : ZMod 19)
  push_cast
  rw [show (19 : ZMod 19) = 0 by decide]
  simp

theorem R75Phi19C58 : ∀ A B C D E F G H I : ℤ, ((R75Phi19M A B C D E F G H I).map (Int.castRingHom (ZMod 19)) * R75Phi19P.map (Int.castRingHom (ZMod 19))) 5 8 = (R75Phi19P.map (Int.castRingHom (ZMod 19)) * (R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 5 8 := by
  intro A B C D E F G H I
  have h := congrArg (Int.castRingHom (ZMod 19)) (R75Phi19E58 A B C D E F G H I)
  rw [← Matrix.map_mul, ← Matrix.map_mul]
  simp only [Matrix.map_apply]
  rw [h]
  change (((R75Phi19P * R75Phi19T A B C D E F G H I) 5 8 + 19 * R75Phi19Q A B C D E F G H I 5 8 : ℤ) : ZMod 19) = (((R75Phi19P * R75Phi19T A B C D E F G H I) 5 8 : ℤ) : ZMod 19)
  push_cast
  rw [show (19 : ZMod 19) = 0 by decide]
  simp

theorem R75Phi19C60 : ∀ A B C D E F G H I : ℤ, ((R75Phi19M A B C D E F G H I).map (Int.castRingHom (ZMod 19)) * R75Phi19P.map (Int.castRingHom (ZMod 19))) 6 0 = (R75Phi19P.map (Int.castRingHom (ZMod 19)) * (R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 6 0 := by
  intro A B C D E F G H I
  have h := congrArg (Int.castRingHom (ZMod 19)) (R75Phi19E60 A B C D E F G H I)
  rw [← Matrix.map_mul, ← Matrix.map_mul]
  simp only [Matrix.map_apply]
  rw [h]
  change (((R75Phi19P * R75Phi19T A B C D E F G H I) 6 0 + 19 * R75Phi19Q A B C D E F G H I 6 0 : ℤ) : ZMod 19) = (((R75Phi19P * R75Phi19T A B C D E F G H I) 6 0 : ℤ) : ZMod 19)
  push_cast
  rw [show (19 : ZMod 19) = 0 by decide]
  simp

theorem R75Phi19C61 : ∀ A B C D E F G H I : ℤ, ((R75Phi19M A B C D E F G H I).map (Int.castRingHom (ZMod 19)) * R75Phi19P.map (Int.castRingHom (ZMod 19))) 6 1 = (R75Phi19P.map (Int.castRingHom (ZMod 19)) * (R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 6 1 := by
  intro A B C D E F G H I
  have h := congrArg (Int.castRingHom (ZMod 19)) (R75Phi19E61 A B C D E F G H I)
  rw [← Matrix.map_mul, ← Matrix.map_mul]
  simp only [Matrix.map_apply]
  rw [h]
  change (((R75Phi19P * R75Phi19T A B C D E F G H I) 6 1 + 19 * R75Phi19Q A B C D E F G H I 6 1 : ℤ) : ZMod 19) = (((R75Phi19P * R75Phi19T A B C D E F G H I) 6 1 : ℤ) : ZMod 19)
  push_cast
  rw [show (19 : ZMod 19) = 0 by decide]
  simp

theorem R75Phi19C62 : ∀ A B C D E F G H I : ℤ, ((R75Phi19M A B C D E F G H I).map (Int.castRingHom (ZMod 19)) * R75Phi19P.map (Int.castRingHom (ZMod 19))) 6 2 = (R75Phi19P.map (Int.castRingHom (ZMod 19)) * (R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 6 2 := by
  intro A B C D E F G H I
  have h := congrArg (Int.castRingHom (ZMod 19)) (R75Phi19E62 A B C D E F G H I)
  rw [← Matrix.map_mul, ← Matrix.map_mul]
  simp only [Matrix.map_apply]
  rw [h]
  change (((R75Phi19P * R75Phi19T A B C D E F G H I) 6 2 + 19 * R75Phi19Q A B C D E F G H I 6 2 : ℤ) : ZMod 19) = (((R75Phi19P * R75Phi19T A B C D E F G H I) 6 2 : ℤ) : ZMod 19)
  push_cast
  rw [show (19 : ZMod 19) = 0 by decide]
  simp

theorem R75Phi19C63 : ∀ A B C D E F G H I : ℤ, ((R75Phi19M A B C D E F G H I).map (Int.castRingHom (ZMod 19)) * R75Phi19P.map (Int.castRingHom (ZMod 19))) 6 3 = (R75Phi19P.map (Int.castRingHom (ZMod 19)) * (R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 6 3 := by
  intro A B C D E F G H I
  have h := congrArg (Int.castRingHom (ZMod 19)) (R75Phi19E63 A B C D E F G H I)
  rw [← Matrix.map_mul, ← Matrix.map_mul]
  simp only [Matrix.map_apply]
  rw [h]
  change (((R75Phi19P * R75Phi19T A B C D E F G H I) 6 3 + 19 * R75Phi19Q A B C D E F G H I 6 3 : ℤ) : ZMod 19) = (((R75Phi19P * R75Phi19T A B C D E F G H I) 6 3 : ℤ) : ZMod 19)
  push_cast
  rw [show (19 : ZMod 19) = 0 by decide]
  simp

theorem R75Phi19C64 : ∀ A B C D E F G H I : ℤ, ((R75Phi19M A B C D E F G H I).map (Int.castRingHom (ZMod 19)) * R75Phi19P.map (Int.castRingHom (ZMod 19))) 6 4 = (R75Phi19P.map (Int.castRingHom (ZMod 19)) * (R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 6 4 := by
  intro A B C D E F G H I
  have h := congrArg (Int.castRingHom (ZMod 19)) (R75Phi19E64 A B C D E F G H I)
  rw [← Matrix.map_mul, ← Matrix.map_mul]
  simp only [Matrix.map_apply]
  rw [h]
  change (((R75Phi19P * R75Phi19T A B C D E F G H I) 6 4 + 19 * R75Phi19Q A B C D E F G H I 6 4 : ℤ) : ZMod 19) = (((R75Phi19P * R75Phi19T A B C D E F G H I) 6 4 : ℤ) : ZMod 19)
  push_cast
  rw [show (19 : ZMod 19) = 0 by decide]
  simp

theorem R75Phi19C65 : ∀ A B C D E F G H I : ℤ, ((R75Phi19M A B C D E F G H I).map (Int.castRingHom (ZMod 19)) * R75Phi19P.map (Int.castRingHom (ZMod 19))) 6 5 = (R75Phi19P.map (Int.castRingHom (ZMod 19)) * (R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 6 5 := by
  intro A B C D E F G H I
  have h := congrArg (Int.castRingHom (ZMod 19)) (R75Phi19E65 A B C D E F G H I)
  rw [← Matrix.map_mul, ← Matrix.map_mul]
  simp only [Matrix.map_apply]
  rw [h]
  change (((R75Phi19P * R75Phi19T A B C D E F G H I) 6 5 + 19 * R75Phi19Q A B C D E F G H I 6 5 : ℤ) : ZMod 19) = (((R75Phi19P * R75Phi19T A B C D E F G H I) 6 5 : ℤ) : ZMod 19)
  push_cast
  rw [show (19 : ZMod 19) = 0 by decide]
  simp

theorem R75Phi19C66 : ∀ A B C D E F G H I : ℤ, ((R75Phi19M A B C D E F G H I).map (Int.castRingHom (ZMod 19)) * R75Phi19P.map (Int.castRingHom (ZMod 19))) 6 6 = (R75Phi19P.map (Int.castRingHom (ZMod 19)) * (R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 6 6 := by
  intro A B C D E F G H I
  have h := congrArg (Int.castRingHom (ZMod 19)) (R75Phi19E66 A B C D E F G H I)
  rw [← Matrix.map_mul, ← Matrix.map_mul]
  simp only [Matrix.map_apply]
  rw [h]
  change (((R75Phi19P * R75Phi19T A B C D E F G H I) 6 6 + 19 * R75Phi19Q A B C D E F G H I 6 6 : ℤ) : ZMod 19) = (((R75Phi19P * R75Phi19T A B C D E F G H I) 6 6 : ℤ) : ZMod 19)
  push_cast
  rw [show (19 : ZMod 19) = 0 by decide]
  simp

theorem R75Phi19C67 : ∀ A B C D E F G H I : ℤ, ((R75Phi19M A B C D E F G H I).map (Int.castRingHom (ZMod 19)) * R75Phi19P.map (Int.castRingHom (ZMod 19))) 6 7 = (R75Phi19P.map (Int.castRingHom (ZMod 19)) * (R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 6 7 := by
  intro A B C D E F G H I
  have h := congrArg (Int.castRingHom (ZMod 19)) (R75Phi19E67 A B C D E F G H I)
  rw [← Matrix.map_mul, ← Matrix.map_mul]
  simp only [Matrix.map_apply]
  rw [h]
  change (((R75Phi19P * R75Phi19T A B C D E F G H I) 6 7 + 19 * R75Phi19Q A B C D E F G H I 6 7 : ℤ) : ZMod 19) = (((R75Phi19P * R75Phi19T A B C D E F G H I) 6 7 : ℤ) : ZMod 19)
  push_cast
  rw [show (19 : ZMod 19) = 0 by decide]
  simp

theorem R75Phi19C68 : ∀ A B C D E F G H I : ℤ, ((R75Phi19M A B C D E F G H I).map (Int.castRingHom (ZMod 19)) * R75Phi19P.map (Int.castRingHom (ZMod 19))) 6 8 = (R75Phi19P.map (Int.castRingHom (ZMod 19)) * (R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 6 8 := by
  intro A B C D E F G H I
  have h := congrArg (Int.castRingHom (ZMod 19)) (R75Phi19E68 A B C D E F G H I)
  rw [← Matrix.map_mul, ← Matrix.map_mul]
  simp only [Matrix.map_apply]
  rw [h]
  change (((R75Phi19P * R75Phi19T A B C D E F G H I) 6 8 + 19 * R75Phi19Q A B C D E F G H I 6 8 : ℤ) : ZMod 19) = (((R75Phi19P * R75Phi19T A B C D E F G H I) 6 8 : ℤ) : ZMod 19)
  push_cast
  rw [show (19 : ZMod 19) = 0 by decide]
  simp

theorem R75Phi19C70 : ∀ A B C D E F G H I : ℤ, ((R75Phi19M A B C D E F G H I).map (Int.castRingHom (ZMod 19)) * R75Phi19P.map (Int.castRingHom (ZMod 19))) 7 0 = (R75Phi19P.map (Int.castRingHom (ZMod 19)) * (R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 7 0 := by
  intro A B C D E F G H I
  have h := congrArg (Int.castRingHom (ZMod 19)) (R75Phi19E70 A B C D E F G H I)
  rw [← Matrix.map_mul, ← Matrix.map_mul]
  simp only [Matrix.map_apply]
  rw [h]
  change (((R75Phi19P * R75Phi19T A B C D E F G H I) 7 0 + 19 * R75Phi19Q A B C D E F G H I 7 0 : ℤ) : ZMod 19) = (((R75Phi19P * R75Phi19T A B C D E F G H I) 7 0 : ℤ) : ZMod 19)
  push_cast
  rw [show (19 : ZMod 19) = 0 by decide]
  simp

theorem R75Phi19C71 : ∀ A B C D E F G H I : ℤ, ((R75Phi19M A B C D E F G H I).map (Int.castRingHom (ZMod 19)) * R75Phi19P.map (Int.castRingHom (ZMod 19))) 7 1 = (R75Phi19P.map (Int.castRingHom (ZMod 19)) * (R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 7 1 := by
  intro A B C D E F G H I
  have h := congrArg (Int.castRingHom (ZMod 19)) (R75Phi19E71 A B C D E F G H I)
  rw [← Matrix.map_mul, ← Matrix.map_mul]
  simp only [Matrix.map_apply]
  rw [h]
  change (((R75Phi19P * R75Phi19T A B C D E F G H I) 7 1 + 19 * R75Phi19Q A B C D E F G H I 7 1 : ℤ) : ZMod 19) = (((R75Phi19P * R75Phi19T A B C D E F G H I) 7 1 : ℤ) : ZMod 19)
  push_cast
  rw [show (19 : ZMod 19) = 0 by decide]
  simp

theorem R75Phi19C72 : ∀ A B C D E F G H I : ℤ, ((R75Phi19M A B C D E F G H I).map (Int.castRingHom (ZMod 19)) * R75Phi19P.map (Int.castRingHom (ZMod 19))) 7 2 = (R75Phi19P.map (Int.castRingHom (ZMod 19)) * (R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 7 2 := by
  intro A B C D E F G H I
  have h := congrArg (Int.castRingHom (ZMod 19)) (R75Phi19E72 A B C D E F G H I)
  rw [← Matrix.map_mul, ← Matrix.map_mul]
  simp only [Matrix.map_apply]
  rw [h]
  change (((R75Phi19P * R75Phi19T A B C D E F G H I) 7 2 + 19 * R75Phi19Q A B C D E F G H I 7 2 : ℤ) : ZMod 19) = (((R75Phi19P * R75Phi19T A B C D E F G H I) 7 2 : ℤ) : ZMod 19)
  push_cast
  rw [show (19 : ZMod 19) = 0 by decide]
  simp

theorem R75Phi19C73 : ∀ A B C D E F G H I : ℤ, ((R75Phi19M A B C D E F G H I).map (Int.castRingHom (ZMod 19)) * R75Phi19P.map (Int.castRingHom (ZMod 19))) 7 3 = (R75Phi19P.map (Int.castRingHom (ZMod 19)) * (R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 7 3 := by
  intro A B C D E F G H I
  have h := congrArg (Int.castRingHom (ZMod 19)) (R75Phi19E73 A B C D E F G H I)
  rw [← Matrix.map_mul, ← Matrix.map_mul]
  simp only [Matrix.map_apply]
  rw [h]
  change (((R75Phi19P * R75Phi19T A B C D E F G H I) 7 3 + 19 * R75Phi19Q A B C D E F G H I 7 3 : ℤ) : ZMod 19) = (((R75Phi19P * R75Phi19T A B C D E F G H I) 7 3 : ℤ) : ZMod 19)
  push_cast
  rw [show (19 : ZMod 19) = 0 by decide]
  simp

theorem R75Phi19C74 : ∀ A B C D E F G H I : ℤ, ((R75Phi19M A B C D E F G H I).map (Int.castRingHom (ZMod 19)) * R75Phi19P.map (Int.castRingHom (ZMod 19))) 7 4 = (R75Phi19P.map (Int.castRingHom (ZMod 19)) * (R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 7 4 := by
  intro A B C D E F G H I
  have h := congrArg (Int.castRingHom (ZMod 19)) (R75Phi19E74 A B C D E F G H I)
  rw [← Matrix.map_mul, ← Matrix.map_mul]
  simp only [Matrix.map_apply]
  rw [h]
  change (((R75Phi19P * R75Phi19T A B C D E F G H I) 7 4 + 19 * R75Phi19Q A B C D E F G H I 7 4 : ℤ) : ZMod 19) = (((R75Phi19P * R75Phi19T A B C D E F G H I) 7 4 : ℤ) : ZMod 19)
  push_cast
  rw [show (19 : ZMod 19) = 0 by decide]
  simp

theorem R75Phi19C75 : ∀ A B C D E F G H I : ℤ, ((R75Phi19M A B C D E F G H I).map (Int.castRingHom (ZMod 19)) * R75Phi19P.map (Int.castRingHom (ZMod 19))) 7 5 = (R75Phi19P.map (Int.castRingHom (ZMod 19)) * (R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 7 5 := by
  intro A B C D E F G H I
  have h := congrArg (Int.castRingHom (ZMod 19)) (R75Phi19E75 A B C D E F G H I)
  rw [← Matrix.map_mul, ← Matrix.map_mul]
  simp only [Matrix.map_apply]
  rw [h]
  change (((R75Phi19P * R75Phi19T A B C D E F G H I) 7 5 + 19 * R75Phi19Q A B C D E F G H I 7 5 : ℤ) : ZMod 19) = (((R75Phi19P * R75Phi19T A B C D E F G H I) 7 5 : ℤ) : ZMod 19)
  push_cast
  rw [show (19 : ZMod 19) = 0 by decide]
  simp

theorem R75Phi19C76 : ∀ A B C D E F G H I : ℤ, ((R75Phi19M A B C D E F G H I).map (Int.castRingHom (ZMod 19)) * R75Phi19P.map (Int.castRingHom (ZMod 19))) 7 6 = (R75Phi19P.map (Int.castRingHom (ZMod 19)) * (R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 7 6 := by
  intro A B C D E F G H I
  have h := congrArg (Int.castRingHom (ZMod 19)) (R75Phi19E76 A B C D E F G H I)
  rw [← Matrix.map_mul, ← Matrix.map_mul]
  simp only [Matrix.map_apply]
  rw [h]
  change (((R75Phi19P * R75Phi19T A B C D E F G H I) 7 6 + 19 * R75Phi19Q A B C D E F G H I 7 6 : ℤ) : ZMod 19) = (((R75Phi19P * R75Phi19T A B C D E F G H I) 7 6 : ℤ) : ZMod 19)
  push_cast
  rw [show (19 : ZMod 19) = 0 by decide]
  simp

theorem R75Phi19C77 : ∀ A B C D E F G H I : ℤ, ((R75Phi19M A B C D E F G H I).map (Int.castRingHom (ZMod 19)) * R75Phi19P.map (Int.castRingHom (ZMod 19))) 7 7 = (R75Phi19P.map (Int.castRingHom (ZMod 19)) * (R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 7 7 := by
  intro A B C D E F G H I
  have h := congrArg (Int.castRingHom (ZMod 19)) (R75Phi19E77 A B C D E F G H I)
  rw [← Matrix.map_mul, ← Matrix.map_mul]
  simp only [Matrix.map_apply]
  rw [h]
  change (((R75Phi19P * R75Phi19T A B C D E F G H I) 7 7 + 19 * R75Phi19Q A B C D E F G H I 7 7 : ℤ) : ZMod 19) = (((R75Phi19P * R75Phi19T A B C D E F G H I) 7 7 : ℤ) : ZMod 19)
  push_cast
  rw [show (19 : ZMod 19) = 0 by decide]
  simp

theorem R75Phi19C78 : ∀ A B C D E F G H I : ℤ, ((R75Phi19M A B C D E F G H I).map (Int.castRingHom (ZMod 19)) * R75Phi19P.map (Int.castRingHom (ZMod 19))) 7 8 = (R75Phi19P.map (Int.castRingHom (ZMod 19)) * (R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 7 8 := by
  intro A B C D E F G H I
  have h := congrArg (Int.castRingHom (ZMod 19)) (R75Phi19E78 A B C D E F G H I)
  rw [← Matrix.map_mul, ← Matrix.map_mul]
  simp only [Matrix.map_apply]
  rw [h]
  change (((R75Phi19P * R75Phi19T A B C D E F G H I) 7 8 + 19 * R75Phi19Q A B C D E F G H I 7 8 : ℤ) : ZMod 19) = (((R75Phi19P * R75Phi19T A B C D E F G H I) 7 8 : ℤ) : ZMod 19)
  push_cast
  rw [show (19 : ZMod 19) = 0 by decide]
  simp

theorem R75Phi19C80 : ∀ A B C D E F G H I : ℤ, ((R75Phi19M A B C D E F G H I).map (Int.castRingHom (ZMod 19)) * R75Phi19P.map (Int.castRingHom (ZMod 19))) 8 0 = (R75Phi19P.map (Int.castRingHom (ZMod 19)) * (R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 8 0 := by
  intro A B C D E F G H I
  have h := congrArg (Int.castRingHom (ZMod 19)) (R75Phi19E80 A B C D E F G H I)
  rw [← Matrix.map_mul, ← Matrix.map_mul]
  simp only [Matrix.map_apply]
  rw [h]
  change (((R75Phi19P * R75Phi19T A B C D E F G H I) 8 0 + 19 * R75Phi19Q A B C D E F G H I 8 0 : ℤ) : ZMod 19) = (((R75Phi19P * R75Phi19T A B C D E F G H I) 8 0 : ℤ) : ZMod 19)
  push_cast
  rw [show (19 : ZMod 19) = 0 by decide]
  simp

theorem R75Phi19C81 : ∀ A B C D E F G H I : ℤ, ((R75Phi19M A B C D E F G H I).map (Int.castRingHom (ZMod 19)) * R75Phi19P.map (Int.castRingHom (ZMod 19))) 8 1 = (R75Phi19P.map (Int.castRingHom (ZMod 19)) * (R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 8 1 := by
  intro A B C D E F G H I
  have h := congrArg (Int.castRingHom (ZMod 19)) (R75Phi19E81 A B C D E F G H I)
  rw [← Matrix.map_mul, ← Matrix.map_mul]
  simp only [Matrix.map_apply]
  rw [h]
  change (((R75Phi19P * R75Phi19T A B C D E F G H I) 8 1 + 19 * R75Phi19Q A B C D E F G H I 8 1 : ℤ) : ZMod 19) = (((R75Phi19P * R75Phi19T A B C D E F G H I) 8 1 : ℤ) : ZMod 19)
  push_cast
  rw [show (19 : ZMod 19) = 0 by decide]
  simp

theorem R75Phi19C82 : ∀ A B C D E F G H I : ℤ, ((R75Phi19M A B C D E F G H I).map (Int.castRingHom (ZMod 19)) * R75Phi19P.map (Int.castRingHom (ZMod 19))) 8 2 = (R75Phi19P.map (Int.castRingHom (ZMod 19)) * (R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 8 2 := by
  intro A B C D E F G H I
  have h := congrArg (Int.castRingHom (ZMod 19)) (R75Phi19E82 A B C D E F G H I)
  rw [← Matrix.map_mul, ← Matrix.map_mul]
  simp only [Matrix.map_apply]
  rw [h]
  change (((R75Phi19P * R75Phi19T A B C D E F G H I) 8 2 + 19 * R75Phi19Q A B C D E F G H I 8 2 : ℤ) : ZMod 19) = (((R75Phi19P * R75Phi19T A B C D E F G H I) 8 2 : ℤ) : ZMod 19)
  push_cast
  rw [show (19 : ZMod 19) = 0 by decide]
  simp

theorem R75Phi19C83 : ∀ A B C D E F G H I : ℤ, ((R75Phi19M A B C D E F G H I).map (Int.castRingHom (ZMod 19)) * R75Phi19P.map (Int.castRingHom (ZMod 19))) 8 3 = (R75Phi19P.map (Int.castRingHom (ZMod 19)) * (R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 8 3 := by
  intro A B C D E F G H I
  have h := congrArg (Int.castRingHom (ZMod 19)) (R75Phi19E83 A B C D E F G H I)
  rw [← Matrix.map_mul, ← Matrix.map_mul]
  simp only [Matrix.map_apply]
  rw [h]
  change (((R75Phi19P * R75Phi19T A B C D E F G H I) 8 3 + 19 * R75Phi19Q A B C D E F G H I 8 3 : ℤ) : ZMod 19) = (((R75Phi19P * R75Phi19T A B C D E F G H I) 8 3 : ℤ) : ZMod 19)
  push_cast
  rw [show (19 : ZMod 19) = 0 by decide]
  simp

theorem R75Phi19C84 : ∀ A B C D E F G H I : ℤ, ((R75Phi19M A B C D E F G H I).map (Int.castRingHom (ZMod 19)) * R75Phi19P.map (Int.castRingHom (ZMod 19))) 8 4 = (R75Phi19P.map (Int.castRingHom (ZMod 19)) * (R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 8 4 := by
  intro A B C D E F G H I
  have h := congrArg (Int.castRingHom (ZMod 19)) (R75Phi19E84 A B C D E F G H I)
  rw [← Matrix.map_mul, ← Matrix.map_mul]
  simp only [Matrix.map_apply]
  rw [h]
  change (((R75Phi19P * R75Phi19T A B C D E F G H I) 8 4 + 19 * R75Phi19Q A B C D E F G H I 8 4 : ℤ) : ZMod 19) = (((R75Phi19P * R75Phi19T A B C D E F G H I) 8 4 : ℤ) : ZMod 19)
  push_cast
  rw [show (19 : ZMod 19) = 0 by decide]
  simp

theorem R75Phi19C85 : ∀ A B C D E F G H I : ℤ, ((R75Phi19M A B C D E F G H I).map (Int.castRingHom (ZMod 19)) * R75Phi19P.map (Int.castRingHom (ZMod 19))) 8 5 = (R75Phi19P.map (Int.castRingHom (ZMod 19)) * (R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 8 5 := by
  intro A B C D E F G H I
  have h := congrArg (Int.castRingHom (ZMod 19)) (R75Phi19E85 A B C D E F G H I)
  rw [← Matrix.map_mul, ← Matrix.map_mul]
  simp only [Matrix.map_apply]
  rw [h]
  change (((R75Phi19P * R75Phi19T A B C D E F G H I) 8 5 + 19 * R75Phi19Q A B C D E F G H I 8 5 : ℤ) : ZMod 19) = (((R75Phi19P * R75Phi19T A B C D E F G H I) 8 5 : ℤ) : ZMod 19)
  push_cast
  rw [show (19 : ZMod 19) = 0 by decide]
  simp

theorem R75Phi19C86 : ∀ A B C D E F G H I : ℤ, ((R75Phi19M A B C D E F G H I).map (Int.castRingHom (ZMod 19)) * R75Phi19P.map (Int.castRingHom (ZMod 19))) 8 6 = (R75Phi19P.map (Int.castRingHom (ZMod 19)) * (R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 8 6 := by
  intro A B C D E F G H I
  have h := congrArg (Int.castRingHom (ZMod 19)) (R75Phi19E86 A B C D E F G H I)
  rw [← Matrix.map_mul, ← Matrix.map_mul]
  simp only [Matrix.map_apply]
  rw [h]
  change (((R75Phi19P * R75Phi19T A B C D E F G H I) 8 6 + 19 * R75Phi19Q A B C D E F G H I 8 6 : ℤ) : ZMod 19) = (((R75Phi19P * R75Phi19T A B C D E F G H I) 8 6 : ℤ) : ZMod 19)
  push_cast
  rw [show (19 : ZMod 19) = 0 by decide]
  simp

theorem R75Phi19C87 : ∀ A B C D E F G H I : ℤ, ((R75Phi19M A B C D E F G H I).map (Int.castRingHom (ZMod 19)) * R75Phi19P.map (Int.castRingHom (ZMod 19))) 8 7 = (R75Phi19P.map (Int.castRingHom (ZMod 19)) * (R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 8 7 := by
  intro A B C D E F G H I
  have h := congrArg (Int.castRingHom (ZMod 19)) (R75Phi19E87 A B C D E F G H I)
  rw [← Matrix.map_mul, ← Matrix.map_mul]
  simp only [Matrix.map_apply]
  rw [h]
  change (((R75Phi19P * R75Phi19T A B C D E F G H I) 8 7 + 19 * R75Phi19Q A B C D E F G H I 8 7 : ℤ) : ZMod 19) = (((R75Phi19P * R75Phi19T A B C D E F G H I) 8 7 : ℤ) : ZMod 19)
  push_cast
  rw [show (19 : ZMod 19) = 0 by decide]
  simp

theorem R75Phi19C88 : ∀ A B C D E F G H I : ℤ, ((R75Phi19M A B C D E F G H I).map (Int.castRingHom (ZMod 19)) * R75Phi19P.map (Int.castRingHom (ZMod 19))) 8 8 = (R75Phi19P.map (Int.castRingHom (ZMod 19)) * (R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 8 8 := by
  intro A B C D E F G H I
  have h := congrArg (Int.castRingHom (ZMod 19)) (R75Phi19E88 A B C D E F G H I)
  rw [← Matrix.map_mul, ← Matrix.map_mul]
  simp only [Matrix.map_apply]
  rw [h]
  change (((R75Phi19P * R75Phi19T A B C D E F G H I) 8 8 + 19 * R75Phi19Q A B C D E F G H I 8 8 : ℤ) : ZMod 19) = (((R75Phi19P * R75Phi19T A B C D E F G H I) 8 8 : ℤ) : ZMod 19)
  push_cast
  rw [show (19 : ZMod 19) = 0 by decide]
  simp

theorem R75Phi19Conj : ∀ A B C D E F G H I : ℤ, (R75Phi19M A B C D E F G H I).map (Int.castRingHom (ZMod 19)) * R75Phi19P.map (Int.castRingHom (ZMod 19)) = R75Phi19P.map (Int.castRingHom (ZMod 19)) * (R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19)) := by
  intro A B C D E F G H I
  ext i j
  fin_cases i <;> fin_cases j
  · exact R75Phi19C00 A B C D E F G H I
  · exact R75Phi19C01 A B C D E F G H I
  · exact R75Phi19C02 A B C D E F G H I
  · exact R75Phi19C03 A B C D E F G H I
  · exact R75Phi19C04 A B C D E F G H I
  · exact R75Phi19C05 A B C D E F G H I
  · exact R75Phi19C06 A B C D E F G H I
  · exact R75Phi19C07 A B C D E F G H I
  · exact R75Phi19C08 A B C D E F G H I
  · exact R75Phi19C10 A B C D E F G H I
  · exact R75Phi19C11 A B C D E F G H I
  · exact R75Phi19C12 A B C D E F G H I
  · exact R75Phi19C13 A B C D E F G H I
  · exact R75Phi19C14 A B C D E F G H I
  · exact R75Phi19C15 A B C D E F G H I
  · exact R75Phi19C16 A B C D E F G H I
  · exact R75Phi19C17 A B C D E F G H I
  · exact R75Phi19C18 A B C D E F G H I
  · exact R75Phi19C20 A B C D E F G H I
  · exact R75Phi19C21 A B C D E F G H I
  · exact R75Phi19C22 A B C D E F G H I
  · exact R75Phi19C23 A B C D E F G H I
  · exact R75Phi19C24 A B C D E F G H I
  · exact R75Phi19C25 A B C D E F G H I
  · exact R75Phi19C26 A B C D E F G H I
  · exact R75Phi19C27 A B C D E F G H I
  · exact R75Phi19C28 A B C D E F G H I
  · exact R75Phi19C30 A B C D E F G H I
  · exact R75Phi19C31 A B C D E F G H I
  · exact R75Phi19C32 A B C D E F G H I
  · exact R75Phi19C33 A B C D E F G H I
  · exact R75Phi19C34 A B C D E F G H I
  · exact R75Phi19C35 A B C D E F G H I
  · exact R75Phi19C36 A B C D E F G H I
  · exact R75Phi19C37 A B C D E F G H I
  · exact R75Phi19C38 A B C D E F G H I
  · exact R75Phi19C40 A B C D E F G H I
  · exact R75Phi19C41 A B C D E F G H I
  · exact R75Phi19C42 A B C D E F G H I
  · exact R75Phi19C43 A B C D E F G H I
  · exact R75Phi19C44 A B C D E F G H I
  · exact R75Phi19C45 A B C D E F G H I
  · exact R75Phi19C46 A B C D E F G H I
  · exact R75Phi19C47 A B C D E F G H I
  · exact R75Phi19C48 A B C D E F G H I
  · exact R75Phi19C50 A B C D E F G H I
  · exact R75Phi19C51 A B C D E F G H I
  · exact R75Phi19C52 A B C D E F G H I
  · exact R75Phi19C53 A B C D E F G H I
  · exact R75Phi19C54 A B C D E F G H I
  · exact R75Phi19C55 A B C D E F G H I
  · exact R75Phi19C56 A B C D E F G H I
  · exact R75Phi19C57 A B C D E F G H I
  · exact R75Phi19C58 A B C D E F G H I
  · exact R75Phi19C60 A B C D E F G H I
  · exact R75Phi19C61 A B C D E F G H I
  · exact R75Phi19C62 A B C D E F G H I
  · exact R75Phi19C63 A B C D E F G H I
  · exact R75Phi19C64 A B C D E F G H I
  · exact R75Phi19C65 A B C D E F G H I
  · exact R75Phi19C66 A B C D E F G H I
  · exact R75Phi19C67 A B C D E F G H I
  · exact R75Phi19C68 A B C D E F G H I
  · exact R75Phi19C70 A B C D E F G H I
  · exact R75Phi19C71 A B C D E F G H I
  · exact R75Phi19C72 A B C D E F G H I
  · exact R75Phi19C73 A B C D E F G H I
  · exact R75Phi19C74 A B C D E F G H I
  · exact R75Phi19C75 A B C D E F G H I
  · exact R75Phi19C76 A B C D E F G H I
  · exact R75Phi19C77 A B C D E F G H I
  · exact R75Phi19C78 A B C D E F G H I
  · exact R75Phi19C80 A B C D E F G H I
  · exact R75Phi19C81 A B C D E F G H I
  · exact R75Phi19C82 A B C D E F G H I
  · exact R75Phi19C83 A B C D E F G H I
  · exact R75Phi19C84 A B C D E F G H I
  · exact R75Phi19C85 A B C D E F G H I
  · exact R75Phi19C86 A B C D E F G H I
  · exact R75Phi19C87 A B C D E F G H I
  · exact R75Phi19C88 A B C D E F G H I

theorem R75Phi19V10 : R75Phi19P 1 0 = 0 := rfl

theorem R75Phi19V20 : R75Phi19P 2 0 = 0 := rfl

theorem R75Phi19V21 : R75Phi19P 2 1 = 0 := rfl

theorem R75Phi19V30 : R75Phi19P 3 0 = 0 := rfl

theorem R75Phi19V31 : R75Phi19P 3 1 = 0 := rfl

theorem R75Phi19V32 : R75Phi19P 3 2 = 0 := rfl

theorem R75Phi19V40 : R75Phi19P 4 0 = 0 := rfl

theorem R75Phi19V41 : R75Phi19P 4 1 = 0 := rfl

theorem R75Phi19V42 : R75Phi19P 4 2 = 0 := rfl

theorem R75Phi19V43 : R75Phi19P 4 3 = 0 := rfl

theorem R75Phi19V50 : R75Phi19P 5 0 = 0 := rfl

theorem R75Phi19V51 : R75Phi19P 5 1 = 0 := rfl

theorem R75Phi19V52 : R75Phi19P 5 2 = 0 := rfl

theorem R75Phi19V53 : R75Phi19P 5 3 = 0 := rfl

theorem R75Phi19V54 : R75Phi19P 5 4 = 0 := rfl

theorem R75Phi19V60 : R75Phi19P 6 0 = 0 := rfl

theorem R75Phi19V61 : R75Phi19P 6 1 = 0 := rfl

theorem R75Phi19V62 : R75Phi19P 6 2 = 0 := rfl

theorem R75Phi19V63 : R75Phi19P 6 3 = 0 := rfl

theorem R75Phi19V64 : R75Phi19P 6 4 = 0 := rfl

theorem R75Phi19V65 : R75Phi19P 6 5 = 0 := rfl

theorem R75Phi19V70 : R75Phi19P 7 0 = 0 := rfl

theorem R75Phi19V71 : R75Phi19P 7 1 = 0 := rfl

theorem R75Phi19V72 : R75Phi19P 7 2 = 0 := rfl

theorem R75Phi19V73 : R75Phi19P 7 3 = 0 := rfl

theorem R75Phi19V74 : R75Phi19P 7 4 = 0 := rfl

theorem R75Phi19V75 : R75Phi19P 7 5 = 0 := rfl

theorem R75Phi19V76 : R75Phi19P 7 6 = 0 := rfl

theorem R75Phi19V80 : R75Phi19P 8 0 = 0 := rfl

theorem R75Phi19V81 : R75Phi19P 8 1 = 0 := rfl

theorem R75Phi19V82 : R75Phi19P 8 2 = 0 := rfl

theorem R75Phi19V83 : R75Phi19P 8 3 = 0 := rfl

theorem R75Phi19V84 : R75Phi19P 8 4 = 0 := rfl

theorem R75Phi19V85 : R75Phi19P 8 5 = 0 := rfl

theorem R75Phi19V86 : R75Phi19P 8 6 = 0 := rfl

theorem R75Phi19V87 : R75Phi19P 8 7 = 0 := rfl

theorem R75Phi19W0 : ∀ j : Fin 9, j < 0 → (R75Phi19P.map (Int.castRingHom (ZMod 19))) 0 j = 0 := by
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
  · exact absurd hj (by decide)

theorem R75Phi19W1 : ∀ j : Fin 9, j < 1 → (R75Phi19P.map (Int.castRingHom (ZMod 19))) 1 j = 0 := by
  intro j hj
  fin_cases j
  · exact (congrArg (Int.castRingHom (ZMod 19)) R75Phi19V10).trans (map_zero (Int.castRingHom (ZMod 19)))
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)

theorem R75Phi19W2 : ∀ j : Fin 9, j < 2 → (R75Phi19P.map (Int.castRingHom (ZMod 19))) 2 j = 0 := by
  intro j hj
  fin_cases j
  · exact (congrArg (Int.castRingHom (ZMod 19)) R75Phi19V20).trans (map_zero (Int.castRingHom (ZMod 19)))
  · exact (congrArg (Int.castRingHom (ZMod 19)) R75Phi19V21).trans (map_zero (Int.castRingHom (ZMod 19)))
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)

theorem R75Phi19W3 : ∀ j : Fin 9, j < 3 → (R75Phi19P.map (Int.castRingHom (ZMod 19))) 3 j = 0 := by
  intro j hj
  fin_cases j
  · exact (congrArg (Int.castRingHom (ZMod 19)) R75Phi19V30).trans (map_zero (Int.castRingHom (ZMod 19)))
  · exact (congrArg (Int.castRingHom (ZMod 19)) R75Phi19V31).trans (map_zero (Int.castRingHom (ZMod 19)))
  · exact (congrArg (Int.castRingHom (ZMod 19)) R75Phi19V32).trans (map_zero (Int.castRingHom (ZMod 19)))
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)

theorem R75Phi19W4 : ∀ j : Fin 9, j < 4 → (R75Phi19P.map (Int.castRingHom (ZMod 19))) 4 j = 0 := by
  intro j hj
  fin_cases j
  · exact (congrArg (Int.castRingHom (ZMod 19)) R75Phi19V40).trans (map_zero (Int.castRingHom (ZMod 19)))
  · exact (congrArg (Int.castRingHom (ZMod 19)) R75Phi19V41).trans (map_zero (Int.castRingHom (ZMod 19)))
  · exact (congrArg (Int.castRingHom (ZMod 19)) R75Phi19V42).trans (map_zero (Int.castRingHom (ZMod 19)))
  · exact (congrArg (Int.castRingHom (ZMod 19)) R75Phi19V43).trans (map_zero (Int.castRingHom (ZMod 19)))
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)

theorem R75Phi19W5 : ∀ j : Fin 9, j < 5 → (R75Phi19P.map (Int.castRingHom (ZMod 19))) 5 j = 0 := by
  intro j hj
  fin_cases j
  · exact (congrArg (Int.castRingHom (ZMod 19)) R75Phi19V50).trans (map_zero (Int.castRingHom (ZMod 19)))
  · exact (congrArg (Int.castRingHom (ZMod 19)) R75Phi19V51).trans (map_zero (Int.castRingHom (ZMod 19)))
  · exact (congrArg (Int.castRingHom (ZMod 19)) R75Phi19V52).trans (map_zero (Int.castRingHom (ZMod 19)))
  · exact (congrArg (Int.castRingHom (ZMod 19)) R75Phi19V53).trans (map_zero (Int.castRingHom (ZMod 19)))
  · exact (congrArg (Int.castRingHom (ZMod 19)) R75Phi19V54).trans (map_zero (Int.castRingHom (ZMod 19)))
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)

theorem R75Phi19W6 : ∀ j : Fin 9, j < 6 → (R75Phi19P.map (Int.castRingHom (ZMod 19))) 6 j = 0 := by
  intro j hj
  fin_cases j
  · exact (congrArg (Int.castRingHom (ZMod 19)) R75Phi19V60).trans (map_zero (Int.castRingHom (ZMod 19)))
  · exact (congrArg (Int.castRingHom (ZMod 19)) R75Phi19V61).trans (map_zero (Int.castRingHom (ZMod 19)))
  · exact (congrArg (Int.castRingHom (ZMod 19)) R75Phi19V62).trans (map_zero (Int.castRingHom (ZMod 19)))
  · exact (congrArg (Int.castRingHom (ZMod 19)) R75Phi19V63).trans (map_zero (Int.castRingHom (ZMod 19)))
  · exact (congrArg (Int.castRingHom (ZMod 19)) R75Phi19V64).trans (map_zero (Int.castRingHom (ZMod 19)))
  · exact (congrArg (Int.castRingHom (ZMod 19)) R75Phi19V65).trans (map_zero (Int.castRingHom (ZMod 19)))
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)

theorem R75Phi19W7 : ∀ j : Fin 9, j < 7 → (R75Phi19P.map (Int.castRingHom (ZMod 19))) 7 j = 0 := by
  intro j hj
  fin_cases j
  · exact (congrArg (Int.castRingHom (ZMod 19)) R75Phi19V70).trans (map_zero (Int.castRingHom (ZMod 19)))
  · exact (congrArg (Int.castRingHom (ZMod 19)) R75Phi19V71).trans (map_zero (Int.castRingHom (ZMod 19)))
  · exact (congrArg (Int.castRingHom (ZMod 19)) R75Phi19V72).trans (map_zero (Int.castRingHom (ZMod 19)))
  · exact (congrArg (Int.castRingHom (ZMod 19)) R75Phi19V73).trans (map_zero (Int.castRingHom (ZMod 19)))
  · exact (congrArg (Int.castRingHom (ZMod 19)) R75Phi19V74).trans (map_zero (Int.castRingHom (ZMod 19)))
  · exact (congrArg (Int.castRingHom (ZMod 19)) R75Phi19V75).trans (map_zero (Int.castRingHom (ZMod 19)))
  · exact (congrArg (Int.castRingHom (ZMod 19)) R75Phi19V76).trans (map_zero (Int.castRingHom (ZMod 19)))
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)

theorem R75Phi19W8 : ∀ j : Fin 9, j < 8 → (R75Phi19P.map (Int.castRingHom (ZMod 19))) 8 j = 0 := by
  intro j hj
  fin_cases j
  · exact (congrArg (Int.castRingHom (ZMod 19)) R75Phi19V80).trans (map_zero (Int.castRingHom (ZMod 19)))
  · exact (congrArg (Int.castRingHom (ZMod 19)) R75Phi19V81).trans (map_zero (Int.castRingHom (ZMod 19)))
  · exact (congrArg (Int.castRingHom (ZMod 19)) R75Phi19V82).trans (map_zero (Int.castRingHom (ZMod 19)))
  · exact (congrArg (Int.castRingHom (ZMod 19)) R75Phi19V83).trans (map_zero (Int.castRingHom (ZMod 19)))
  · exact (congrArg (Int.castRingHom (ZMod 19)) R75Phi19V84).trans (map_zero (Int.castRingHom (ZMod 19)))
  · exact (congrArg (Int.castRingHom (ZMod 19)) R75Phi19V85).trans (map_zero (Int.castRingHom (ZMod 19)))
  · exact (congrArg (Int.castRingHom (ZMod 19)) R75Phi19V86).trans (map_zero (Int.castRingHom (ZMod 19)))
  · exact (congrArg (Int.castRingHom (ZMod 19)) R75Phi19V87).trans (map_zero (Int.castRingHom (ZMod 19)))
  · exact absurd hj (by decide)

theorem R75Phi19Ptri : ∀ i j : Fin 9, j < i → (R75Phi19P.map (Int.castRingHom (ZMod 19))) i j = 0 := by
  intro i j hij
  fin_cases i
  · exact R75Phi19W0 j hij
  · exact R75Phi19W1 j hij
  · exact R75Phi19W2 j hij
  · exact R75Phi19W3 j hij
  · exact R75Phi19W4 j hij
  · exact R75Phi19W5 j hij
  · exact R75Phi19W6 j hij
  · exact R75Phi19W7 j hij
  · exact R75Phi19W8 j hij

theorem R75Phi19PD0 : (R75Phi19P.map (Int.castRingHom (ZMod 19))) 0 0 = 1 := by
  simp [R75Phi19P, Matrix.map_apply]

theorem R75Phi19PD1 : (R75Phi19P.map (Int.castRingHom (ZMod 19))) 1 1 = 1 := by
  simp [R75Phi19P, Matrix.map_apply]

theorem R75Phi19PD2 : (R75Phi19P.map (Int.castRingHom (ZMod 19))) 2 2 = 1 := by
  simp [R75Phi19P, Matrix.map_apply]

theorem R75Phi19PD3 : (R75Phi19P.map (Int.castRingHom (ZMod 19))) 3 3 = 1 := by
  simp [R75Phi19P, Matrix.map_apply]

theorem R75Phi19PD4 : (R75Phi19P.map (Int.castRingHom (ZMod 19))) 4 4 = 1 := by
  simp [R75Phi19P, Matrix.map_apply]

theorem R75Phi19PD5 : (R75Phi19P.map (Int.castRingHom (ZMod 19))) 5 5 = 1 := by
  simp [R75Phi19P, Matrix.map_apply]

theorem R75Phi19PD6 : (R75Phi19P.map (Int.castRingHom (ZMod 19))) 6 6 = 1 := by
  simp [R75Phi19P, Matrix.map_apply]

theorem R75Phi19PD7 : (R75Phi19P.map (Int.castRingHom (ZMod 19))) 7 7 = 1 := by
  simp [R75Phi19P, Matrix.map_apply]

theorem R75Phi19PD8 : (R75Phi19P.map (Int.castRingHom (ZMod 19))) 8 8 = 1 := by
  simp [R75Phi19P, Matrix.map_apply]

theorem R75Phi19Pdet : (R75Phi19P.map (Int.castRingHom (ZMod 19))).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (M := R75Phi19P.map (Int.castRingHom (ZMod 19))) R75Phi19Ptri, R75Phi19Prod9, R75Phi19PD0, R75Phi19PD1, R75Phi19PD2, R75Phi19PD3, R75Phi19PD4, R75Phi19PD5, R75Phi19PD6, R75Phi19PD7, R75Phi19PD8]
  norm_num

theorem R75Phi19U01 : ∀ A B C D E F G H I : ℤ, ((R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 0 1 = 0 := by
  intro A B C D E F G H I
  simp [R75Phi19T, Matrix.map_apply]

theorem R75Phi19U02 : ∀ A B C D E F G H I : ℤ, ((R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 0 2 = 0 := by
  intro A B C D E F G H I
  simp [R75Phi19T, Matrix.map_apply]

theorem R75Phi19U03 : ∀ A B C D E F G H I : ℤ, ((R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 0 3 = 0 := by
  intro A B C D E F G H I
  simp [R75Phi19T, Matrix.map_apply]

theorem R75Phi19U04 : ∀ A B C D E F G H I : ℤ, ((R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 0 4 = 0 := by
  intro A B C D E F G H I
  simp [R75Phi19T, Matrix.map_apply]

theorem R75Phi19U05 : ∀ A B C D E F G H I : ℤ, ((R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 0 5 = 0 := by
  intro A B C D E F G H I
  simp [R75Phi19T, Matrix.map_apply]

theorem R75Phi19U06 : ∀ A B C D E F G H I : ℤ, ((R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 0 6 = 0 := by
  intro A B C D E F G H I
  simp [R75Phi19T, Matrix.map_apply]

theorem R75Phi19U07 : ∀ A B C D E F G H I : ℤ, ((R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 0 7 = 0 := by
  intro A B C D E F G H I
  simp [R75Phi19T, Matrix.map_apply]

theorem R75Phi19U08 : ∀ A B C D E F G H I : ℤ, ((R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 0 8 = 0 := by
  intro A B C D E F G H I
  simp [R75Phi19T, Matrix.map_apply]

theorem R75Phi19U12 : ∀ A B C D E F G H I : ℤ, ((R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 1 2 = 0 := by
  intro A B C D E F G H I
  simp [R75Phi19T, Matrix.map_apply]

theorem R75Phi19U13 : ∀ A B C D E F G H I : ℤ, ((R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 1 3 = 0 := by
  intro A B C D E F G H I
  simp [R75Phi19T, Matrix.map_apply]

theorem R75Phi19U14 : ∀ A B C D E F G H I : ℤ, ((R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 1 4 = 0 := by
  intro A B C D E F G H I
  simp [R75Phi19T, Matrix.map_apply]

theorem R75Phi19U15 : ∀ A B C D E F G H I : ℤ, ((R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 1 5 = 0 := by
  intro A B C D E F G H I
  simp [R75Phi19T, Matrix.map_apply]

theorem R75Phi19U16 : ∀ A B C D E F G H I : ℤ, ((R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 1 6 = 0 := by
  intro A B C D E F G H I
  simp [R75Phi19T, Matrix.map_apply]

theorem R75Phi19U17 : ∀ A B C D E F G H I : ℤ, ((R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 1 7 = 0 := by
  intro A B C D E F G H I
  simp [R75Phi19T, Matrix.map_apply]

theorem R75Phi19U18 : ∀ A B C D E F G H I : ℤ, ((R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 1 8 = 0 := by
  intro A B C D E F G H I
  simp [R75Phi19T, Matrix.map_apply]

theorem R75Phi19U23 : ∀ A B C D E F G H I : ℤ, ((R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 2 3 = 0 := by
  intro A B C D E F G H I
  simp [R75Phi19T, Matrix.map_apply]

theorem R75Phi19U24 : ∀ A B C D E F G H I : ℤ, ((R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 2 4 = 0 := by
  intro A B C D E F G H I
  simp [R75Phi19T, Matrix.map_apply]

theorem R75Phi19U25 : ∀ A B C D E F G H I : ℤ, ((R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 2 5 = 0 := by
  intro A B C D E F G H I
  simp [R75Phi19T, Matrix.map_apply]

theorem R75Phi19U26 : ∀ A B C D E F G H I : ℤ, ((R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 2 6 = 0 := by
  intro A B C D E F G H I
  simp [R75Phi19T, Matrix.map_apply]

theorem R75Phi19U27 : ∀ A B C D E F G H I : ℤ, ((R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 2 7 = 0 := by
  intro A B C D E F G H I
  simp [R75Phi19T, Matrix.map_apply]

theorem R75Phi19U28 : ∀ A B C D E F G H I : ℤ, ((R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 2 8 = 0 := by
  intro A B C D E F G H I
  simp [R75Phi19T, Matrix.map_apply]

theorem R75Phi19U34 : ∀ A B C D E F G H I : ℤ, ((R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 3 4 = 0 := by
  intro A B C D E F G H I
  simp [R75Phi19T, Matrix.map_apply]

theorem R75Phi19U35 : ∀ A B C D E F G H I : ℤ, ((R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 3 5 = 0 := by
  intro A B C D E F G H I
  simp [R75Phi19T, Matrix.map_apply]

theorem R75Phi19U36 : ∀ A B C D E F G H I : ℤ, ((R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 3 6 = 0 := by
  intro A B C D E F G H I
  simp [R75Phi19T, Matrix.map_apply]

theorem R75Phi19U37 : ∀ A B C D E F G H I : ℤ, ((R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 3 7 = 0 := by
  intro A B C D E F G H I
  simp [R75Phi19T, Matrix.map_apply]

theorem R75Phi19U38 : ∀ A B C D E F G H I : ℤ, ((R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 3 8 = 0 := by
  intro A B C D E F G H I
  simp [R75Phi19T, Matrix.map_apply]

theorem R75Phi19U45 : ∀ A B C D E F G H I : ℤ, ((R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 4 5 = 0 := by
  intro A B C D E F G H I
  simp [R75Phi19T, Matrix.map_apply]

theorem R75Phi19U46 : ∀ A B C D E F G H I : ℤ, ((R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 4 6 = 0 := by
  intro A B C D E F G H I
  simp [R75Phi19T, Matrix.map_apply]

theorem R75Phi19U47 : ∀ A B C D E F G H I : ℤ, ((R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 4 7 = 0 := by
  intro A B C D E F G H I
  simp [R75Phi19T, Matrix.map_apply]

theorem R75Phi19U48 : ∀ A B C D E F G H I : ℤ, ((R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 4 8 = 0 := by
  intro A B C D E F G H I
  simp [R75Phi19T, Matrix.map_apply]

theorem R75Phi19U56 : ∀ A B C D E F G H I : ℤ, ((R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 5 6 = 0 := by
  intro A B C D E F G H I
  simp [R75Phi19T, Matrix.map_apply]

theorem R75Phi19U57 : ∀ A B C D E F G H I : ℤ, ((R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 5 7 = 0 := by
  intro A B C D E F G H I
  simp [R75Phi19T, Matrix.map_apply]

theorem R75Phi19U58 : ∀ A B C D E F G H I : ℤ, ((R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 5 8 = 0 := by
  intro A B C D E F G H I
  simp [R75Phi19T, Matrix.map_apply]

theorem R75Phi19U67 : ∀ A B C D E F G H I : ℤ, ((R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 6 7 = 0 := by
  intro A B C D E F G H I
  simp [R75Phi19T, Matrix.map_apply]

theorem R75Phi19U68 : ∀ A B C D E F G H I : ℤ, ((R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 6 8 = 0 := by
  intro A B C D E F G H I
  simp [R75Phi19T, Matrix.map_apply]

theorem R75Phi19U78 : ∀ A B C D E F G H I : ℤ, ((R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 7 8 = 0 := by
  intro A B C D E F G H I
  simp [R75Phi19T, Matrix.map_apply]

theorem R75Phi19X0 : ∀ A B C D E F G H I : ℤ, ∀ j : Fin 9, 0 < j → ((R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 0 j = 0 := by
  intro A B C D E F G H I j hj
  fin_cases j
  · exact absurd hj (by decide)
  · exact R75Phi19U01 A B C D E F G H I
  · exact R75Phi19U02 A B C D E F G H I
  · exact R75Phi19U03 A B C D E F G H I
  · exact R75Phi19U04 A B C D E F G H I
  · exact R75Phi19U05 A B C D E F G H I
  · exact R75Phi19U06 A B C D E F G H I
  · exact R75Phi19U07 A B C D E F G H I
  · exact R75Phi19U08 A B C D E F G H I

theorem R75Phi19X1 : ∀ A B C D E F G H I : ℤ, ∀ j : Fin 9, 1 < j → ((R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 1 j = 0 := by
  intro A B C D E F G H I j hj
  fin_cases j
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact R75Phi19U12 A B C D E F G H I
  · exact R75Phi19U13 A B C D E F G H I
  · exact R75Phi19U14 A B C D E F G H I
  · exact R75Phi19U15 A B C D E F G H I
  · exact R75Phi19U16 A B C D E F G H I
  · exact R75Phi19U17 A B C D E F G H I
  · exact R75Phi19U18 A B C D E F G H I

theorem R75Phi19X2 : ∀ A B C D E F G H I : ℤ, ∀ j : Fin 9, 2 < j → ((R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 2 j = 0 := by
  intro A B C D E F G H I j hj
  fin_cases j
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact R75Phi19U23 A B C D E F G H I
  · exact R75Phi19U24 A B C D E F G H I
  · exact R75Phi19U25 A B C D E F G H I
  · exact R75Phi19U26 A B C D E F G H I
  · exact R75Phi19U27 A B C D E F G H I
  · exact R75Phi19U28 A B C D E F G H I

theorem R75Phi19X3 : ∀ A B C D E F G H I : ℤ, ∀ j : Fin 9, 3 < j → ((R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 3 j = 0 := by
  intro A B C D E F G H I j hj
  fin_cases j
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact R75Phi19U34 A B C D E F G H I
  · exact R75Phi19U35 A B C D E F G H I
  · exact R75Phi19U36 A B C D E F G H I
  · exact R75Phi19U37 A B C D E F G H I
  · exact R75Phi19U38 A B C D E F G H I

theorem R75Phi19X4 : ∀ A B C D E F G H I : ℤ, ∀ j : Fin 9, 4 < j → ((R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 4 j = 0 := by
  intro A B C D E F G H I j hj
  fin_cases j
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact R75Phi19U45 A B C D E F G H I
  · exact R75Phi19U46 A B C D E F G H I
  · exact R75Phi19U47 A B C D E F G H I
  · exact R75Phi19U48 A B C D E F G H I

theorem R75Phi19X5 : ∀ A B C D E F G H I : ℤ, ∀ j : Fin 9, 5 < j → ((R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 5 j = 0 := by
  intro A B C D E F G H I j hj
  fin_cases j
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact R75Phi19U56 A B C D E F G H I
  · exact R75Phi19U57 A B C D E F G H I
  · exact R75Phi19U58 A B C D E F G H I

theorem R75Phi19X6 : ∀ A B C D E F G H I : ℤ, ∀ j : Fin 9, 6 < j → ((R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 6 j = 0 := by
  intro A B C D E F G H I j hj
  fin_cases j
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact R75Phi19U67 A B C D E F G H I
  · exact R75Phi19U68 A B C D E F G H I

theorem R75Phi19X7 : ∀ A B C D E F G H I : ℤ, ∀ j : Fin 9, 7 < j → ((R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 7 j = 0 := by
  intro A B C D E F G H I j hj
  fin_cases j
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact R75Phi19U78 A B C D E F G H I

theorem R75Phi19X8 : ∀ A B C D E F G H I : ℤ, ∀ j : Fin 9, 8 < j → ((R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 8 j = 0 := by
  intro A B C D E F G H I j hj
  fin_cases j
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)

theorem R75Phi19Ttri : ∀ A B C D E F G H I : ℤ, ∀ i j : Fin 9, i < j → ((R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) i j = 0 := by
  intro A B C D E F G H I i j hij
  fin_cases i
  · exact R75Phi19X0 A B C D E F G H I j hij
  · exact R75Phi19X1 A B C D E F G H I j hij
  · exact R75Phi19X2 A B C D E F G H I j hij
  · exact R75Phi19X3 A B C D E F G H I j hij
  · exact R75Phi19X4 A B C D E F G H I j hij
  · exact R75Phi19X5 A B C D E F G H I j hij
  · exact R75Phi19X6 A B C D E F G H I j hij
  · exact R75Phi19X7 A B C D E F G H I j hij
  · exact R75Phi19X8 A B C D E F G H I j hij

theorem R75Phi19TD0 : ∀ A B C D E F G H I : ℤ, ((R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 0 0 = ((A + 2 * B + 4 * C + 8 * D + 16 * E + 32 * F + 64 * G + 128 * H + 256 * I : ℤ) : ZMod 19) := by
  intro A B C D E F G H I
  simp [R75Phi19T, Matrix.map_apply]

theorem R75Phi19TD1 : ∀ A B C D E F G H I : ℤ, ((R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 1 1 = ((A + 2 * B + 4 * C + 8 * D + 16 * E + 32 * F + 64 * G + 128 * H + 256 * I : ℤ) : ZMod 19) := by
  intro A B C D E F G H I
  simp [R75Phi19T, Matrix.map_apply]

theorem R75Phi19TD2 : ∀ A B C D E F G H I : ℤ, ((R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 2 2 = ((A + 2 * B + 4 * C + 8 * D + 16 * E + 32 * F + 64 * G + 128 * H + 256 * I : ℤ) : ZMod 19) := by
  intro A B C D E F G H I
  simp [R75Phi19T, Matrix.map_apply]

theorem R75Phi19TD3 : ∀ A B C D E F G H I : ℤ, ((R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 3 3 = ((A + 2 * B + 4 * C + 8 * D + 16 * E + 32 * F + 64 * G + 128 * H + 256 * I : ℤ) : ZMod 19) := by
  intro A B C D E F G H I
  simp [R75Phi19T, Matrix.map_apply]

theorem R75Phi19TD4 : ∀ A B C D E F G H I : ℤ, ((R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 4 4 = ((A + 2 * B + 4 * C + 8 * D + 16 * E + 32 * F + 64 * G + 128 * H + 256 * I : ℤ) : ZMod 19) := by
  intro A B C D E F G H I
  simp [R75Phi19T, Matrix.map_apply]

theorem R75Phi19TD5 : ∀ A B C D E F G H I : ℤ, ((R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 5 5 = ((A + 2 * B + 4 * C + 8 * D + 16 * E + 32 * F + 64 * G + 128 * H + 256 * I : ℤ) : ZMod 19) := by
  intro A B C D E F G H I
  simp [R75Phi19T, Matrix.map_apply]

theorem R75Phi19TD6 : ∀ A B C D E F G H I : ℤ, ((R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 6 6 = ((A + 2 * B + 4 * C + 8 * D + 16 * E + 32 * F + 64 * G + 128 * H + 256 * I : ℤ) : ZMod 19) := by
  intro A B C D E F G H I
  simp [R75Phi19T, Matrix.map_apply]

theorem R75Phi19TD7 : ∀ A B C D E F G H I : ℤ, ((R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 7 7 = ((A + 2 * B + 4 * C + 8 * D + 16 * E + 32 * F + 64 * G + 128 * H + 256 * I : ℤ) : ZMod 19) := by
  intro A B C D E F G H I
  simp [R75Phi19T, Matrix.map_apply]

theorem R75Phi19TD8 : ∀ A B C D E F G H I : ℤ, ((R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))) 8 8 = ((A + 2 * B + 4 * C + 8 * D + 16 * E + 32 * F + 64 * G + 128 * H + 256 * I : ℤ) : ZMod 19) := by
  intro A B C D E F G H I
  simp [R75Phi19T, Matrix.map_apply]

theorem R75Phi19Tdet : ∀ A B C D E F G H I : ℤ, ((R75Phi19T A B C D E F G H I).map (Int.castRingHom (ZMod 19))).det = ((A + 2 * B + 4 * C + 8 * D + 16 * E + 32 * F + 64 * G + 128 * H + 256 * I : ℤ) : ZMod 19) ^ 9 := by
  intro A B C D E F G H I
  rw [Matrix.det_of_isLowerTriangular _ (R75Phi19Ttri A B C D E F G H I), R75Phi19Prod9, R75Phi19TD0 A B C D E F G H I, R75Phi19TD1 A B C D E F G H I, R75Phi19TD2 A B C D E F G H I, R75Phi19TD3 A B C D E F G H I, R75Phi19TD4 A B C D E F G H I, R75Phi19TD5 A B C D E F G H I, R75Phi19TD6 A B C D E F G H I, R75Phi19TD7 A B C D E F G H I, R75Phi19TD8 A B C D E F G H I]
  ring

theorem R75Phi19Det : ∀ A B C D E F G H I : ℤ, ((Matrix.det (R75Phi19M A B C D E F G H I) : ℤ) : ZMod 19) = ((A + 2 * B + 4 * C + 8 * D + 16 * E + 32 * F + 64 * G + 128 * H + 256 * I : ℤ) : ZMod 19) ^ 9 := by
  intro A B C D E F G H I
  have hdet := congrArg Matrix.det (R75Phi19Conj A B C D E F G H I)
  rw [Matrix.det_mul, Matrix.det_mul, R75Phi19Pdet, R75Phi19Tdet A B C D E F G H I] at hdet
  have hcast : ((Matrix.det (R75Phi19M A B C D E F G H I) : ℤ) : ZMod 19) = ((R75Phi19M A B C D E F G H I).map (Int.castRingHom (ZMod 19))).det :=
    Int.cast_det _
  rw [hcast]
  simpa using hdet

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiNineteenTraceNormSieve : ∀ A B C D E F G H I S N : ℤ, (S = 1 ∨ S = (-1)) → N = Matrix.det (Matrix.of ![![A, -I, -H + I, -G + H - 9 * I, -F + G - 9 * H + 10 * I, -E + F - 9 * G + 10 * H - 54 * I, -D + E - 9 * F + 10 * G - 54 * H + 65 * I, -C + D - 9 * E + 10 * F - 54 * G + 65 * H - 273 * I, -B + C - 9 * D + 10 * E - 54 * F + 65 * G - 273 * H + 350 * I], ![B, A - 5 * I, -5 * H + 4 * I, -5 * G + 4 * H - 44 * I, -5 * F + 4 * G - 44 * H + 41 * I, -5 * E + 4 * F - 44 * G + 41 * H - 260 * I, -5 * D + 4 * E - 44 * F + 41 * G - 260 * H + 271 * I, -5 * C + 4 * D - 44 * E + 41 * F - 260 * G + 271 * H - 1300 * I, -5 * B + 4 * C - 44 * D + 41 * E - 260 * F + 271 * G - 1300 * H + 1477 * I], ![C, B + 10 * I, A + 10 * H - 15 * I, 10 * G - 15 * H + 94 * I, 10 * F - 15 * G + 94 * H - 144 * I, 10 * E - 15 * F + 94 * G - 144 * H + 581 * I, 10 * D - 15 * E + 94 * F - 144 * G + 581 * H - 910 * I, 10 * C - 15 * D + 94 * E - 144 * F + 581 * G - 910 * H + 3001 * I, 10 * B - 15 * C + 94 * D - 144 * E + 581 * F - 910 * G + 3001 * H - 4800 * I], ![D, C + 20 * I, B + 20 * H - 10 * I, A + 20 * G - 10 * H + 165 * I, 20 * F - 10 * G + 165 * H - 106 * I, 20 * E - 10 * F + 165 * G - 106 * H + 936 * I, 20 * D - 10 * E + 165 * F - 106 * G + 936 * H - 719 * I, 20 * C - 10 * D + 165 * E - 106 * F + 936 * G - 719 * H + 4550 * I, 20 * B - 10 * C + 165 * D - 106 * E + 936 * F - 719 * G + 4550 * H - 3999 * I], ![E, D - 15 * I, C - 15 * H + 35 * I, B - 15 * G + 35 * H - 145 * I, A - 15 * F + 35 * G - 145 * H + 315 * I, -15 * E + 35 * F - 145 * G + 315 * H - 916 * I, -15 * D + 35 * E - 145 * F + 315 * G - 916 * H + 1911 * I, -15 * C + 35 * D - 145 * E + 315 * F - 916 * G + 1911 * H - 4814 * I, -15 * B + 35 * C - 145 * D + 315 * E - 916 * F + 1911 * G - 4814 * H + 9800 * I], ![F, E - 21 * I, D - 21 * H + 6 * I, C - 21 * G + 6 * H - 154 * I, B - 21 * F + 6 * G - 154 * H + 65 * I, A - 21 * E + 6 * F - 154 * G + 65 * H - 819 * I, -21 * D + 6 * E - 154 * F + 65 * G - 819 * H + 449 * I, -21 * C + 6 * D - 154 * E + 65 * F - 819 * G + 449 * H - 3822 * I, -21 * B + 6 * C - 154 * D + 65 * E - 819 * F + 449 * G - 3822 * H + 2536 * I], ![G, F + 7 * I, E + 7 * H - 28 * I, D + 7 * G - 28 * H + 69 * I, C + 7 * F - 28 * G + 69 * H - 224 * I, B + 7 * E - 28 * F + 69 * G - 224 * H + 443 * I, A + 7 * D - 28 * E + 69 * F - 224 * G + 443 * H - 1274 * I, 7 * C - 28 * D + 69 * E - 224 * F + 443 * G - 1274 * H + 2360 * I, 7 * B - 28 * C + 69 * D - 224 * E + 443 * F - 1274 * G + 2360 * H - 6272 * I], ![H, G + 8 * I, F + 8 * H - I, E + 8 * G - H + 44 * I, D + 8 * F - G + 44 * H - 11 * I, C + 8 * E - F + 44 * G - 11 * H + 208 * I, B + 8 * D - E + 44 * F - 11 * G + 208 * H - 77 * I, A + 8 * C - D + 44 * E - 11 * F + 208 * G - 77 * H + 910 * I, 8 * B - C + 44 * D - 11 * E + 208 * F - 77 * G + 910 * H - 440 * I], ![I, H - I, G - H + 9 * I, F - G + 9 * H - 10 * I, E - F + 9 * G - 10 * H + 54 * I, D - E + 9 * F - 10 * G + 54 * H - 65 * I, C - D + 9 * E - 10 * F + 54 * G - 65 * H + 273 * I, B - C + 9 * D - 10 * E + 54 * F - 65 * G + 273 * H - 350 * I, A - B + 9 * C - 10 * D + 54 * E - 65 * F + 273 * G - 350 * H + 1260 * I]]) → (N = 1 ∨ N = (-1) ∨ N = 2 ∨ N = (-2) ∨ N = 5 ∨ N = (-5)) → (∃ K : ℤ, A + 2 * B + 4 * C + 8 * D + 16 * E + 32 * F + 64 * G + 128 * H + 256 * I = S + 19 * K) → N = S := by
  intro A B C D E F G H I S N hS hN hvals hcong
  obtain ⟨K, hK⟩ := hcong
  have hmod : ((N : ℤ) : ZMod 19) = ((S : ℤ) : ZMod 19) := by
    rw [hN]
    change ((Matrix.det (R75Phi19M A B C D E F G H I) : ℤ) : ZMod 19) = ((S : ℤ) : ZMod 19)
    rw [R75Phi19Det A B C D E F G H I]
    have hu : ((A + 2 * B + 4 * C + 8 * D + 16 * E + 32 * F + 64 * G + 128 * H + 256 * I : ℤ) : ZMod 19) = ((S : ℤ) : ZMod 19) := by
      rw [hK]
      push_cast
      rw [show (19 : ZMod 19) = 0 by decide]
      simp
    rw [hu]
    rcases hS with rfl | rfl <;> decide
  have hdvd : (19 : ℤ) ∣ N - S := by
    have hmeq := (ZMod.intCast_eq_intCast_iff N S 19).mp (by simpa using hmod)
    have hd := (Int.modEq_iff_dvd).mp hmeq
    exact dvd_neg.mp (by simpa using hd)
  obtain ⟨Q, hQ⟩ := hdvd
  rcases hS with hS | hS <;> rcases hvals with h | h | h | h | h | h <;> omega
