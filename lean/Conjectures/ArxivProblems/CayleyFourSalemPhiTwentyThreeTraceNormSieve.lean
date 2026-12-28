import Mathlib

def M76 : ∀ A B C D E F G H I J K : ℤ, Matrix (Fin 11) (Fin 11) ℤ := fun A B C D E F G H I J K => (Matrix.of ![![A, K, J - K, I - J + 11 * K, H - I + 11 * J - 12 * K, G - H + 11 * I - 12 * J + 77 * K, F - G + 11 * H - 12 * I + 77 * J - 90 * K, E - F + 11 * G - 12 * H + 77 * I - 90 * J + 440 * K, D - E + 11 * F - 12 * G + 77 * H - 90 * I + 440 * J - 544 * K, C - D + 11 * E - 12 * F + 77 * G - 90 * H + 440 * I - 544 * J + 2244 * K, B - C + 11 * D - 12 * E + 77 * F - 90 * G + 440 * H - 544 * I + 2244 * J - 2907 * K], ![B, A + 6 * K, 6 * J - 5 * K, 6 * I - 5 * J + 65 * K, 6 * H - 5 * I + 65 * J - 61 * K, 6 * G - 5 * H + 65 * I - 61 * J + 450 * K, 6 * F - 5 * G + 65 * H - 61 * I + 450 * J - 463 * K, 6 * E - 5 * F + 65 * G - 61 * H + 450 * I - 463 * J + 2550 * K, 6 * D - 5 * E + 65 * F - 61 * G + 450 * H - 463 * I + 2550 * J - 2824 * K, 6 * C - 5 * D + 65 * E - 61 * F + 450 * G - 463 * H + 2550 * I - 2824 * J + 12920 * K, 6 * B - 5 * C + 65 * D - 61 * E + 450 * F - 463 * G + 2550 * H - 2824 * I + 12920 * J - 15198 * K], ![C, B - 15 * K, A - 15 * J + 21 * K, -15 * I + 21 * J - 170 * K, -15 * H + 21 * I - 170 * J + 245 * K, -15 * G + 21 * H - 170 * I + 245 * J - 1216 * K, -15 * F + 21 * G - 170 * H + 245 * I - 1216 * J + 1800 * K, -15 * E + 21 * F - 170 * G + 245 * H - 1216 * I + 1800 * J - 7063 * K, -15 * D + 21 * E - 170 * F + 245 * G - 1216 * H + 1800 * I - 7063 * J + 10710 * K, -15 * C + 21 * D - 170 * E + 245 * F - 1216 * G + 1800 * H - 7063 * I + 10710 * J - 36484 * K, -15 * B + 21 * C - 170 * D + 245 * E - 1216 * F + 1800 * G - 7063 * H + 10710 * I - 36484 * J + 56525 * K], ![D, C - 35 * K, B - 35 * J + 20 * K, A - 35 * I + 20 * J - 364 * K, -35 * H + 20 * I - 364 * J + 250 * K, -35 * G + 20 * H - 364 * I + 250 * J - 2450 * K, -35 * F + 20 * G - 364 * H + 250 * I - 2450 * J + 1934 * K, -35 * E + 20 * F - 364 * G + 250 * H - 2450 * I + 1934 * J - 13600 * K, -35 * D + 20 * E - 364 * F + 250 * G - 2450 * H + 1934 * I - 13600 * J + 11977 * K, -35 * C + 20 * D - 364 * E + 250 * F - 2450 * G + 1934 * H - 13600 * I + 11977 * J - 67830 * K, -35 * B + 20 * C - 364 * D + 250 * E - 2450 * F + 1934 * G - 13600 * H + 11977 * I - 67830 * J + 65261 * K], ![E, D + 35 * K, C + 35 * J - 70 * K, B + 35 * I - 70 * J + 405 * K, A + 35 * H - 70 * I + 405 * J - 784 * K, 35 * G - 70 * H + 405 * I - 784 * J + 2945 * K, 35 * F - 70 * G + 405 * H - 784 * I + 2945 * J - 5600 * K, 35 * E - 70 * F + 405 * G - 784 * H + 2945 * I - 5600 * J + 17334 * K, 35 * D - 70 * E + 405 * F - 784 * G + 2945 * H - 5600 * I + 17334 * J - 32640 * K, 35 * C - 70 * D + 405 * E - 784 * F + 2945 * G - 5600 * H + 17334 * I - 32640 * J + 90517 * K, 35 * B - 70 * C + 405 * D - 784 * E + 2945 * F - 5600 * G + 17334 * H - 32640 * I + 90517 * J - 169575 * K], ![F, E + 56 * K, D + 56 * J - 21 * K, C + 56 * I - 21 * J + 546 * K, B + 56 * H - 21 * I + 546 * J - 267 * K, A + 56 * G - 21 * H + 546 * I - 267 * J + 3528 * K, 56 * F - 21 * G + 546 * H - 267 * I + 3528 * J - 2095 * K, 56 * E - 21 * F + 546 * G - 267 * H + 3528 * I - 2095 * J + 19040 * K, 56 * D - 21 * E + 546 * F - 267 * G + 3528 * H - 2095 * I + 19040 * J - 13130 * K, 56 * C - 21 * D + 546 * E - 267 * F + 3528 * G - 2095 * H + 19040 * I - 13130 * J + 93024 * K, 56 * B - 21 * C + 546 * D - 267 * E + 3528 * F - 2095 * G + 19040 * H - 13130 * I + 93024 * J - 72275 * K], ![G, F - 28 * K, E - 28 * J + 84 * K, D - 28 * I + 84 * J - 329 * K, C - 28 * H + 84 * I - 329 * J + 882 * K, B - 28 * G + 84 * H - 329 * I + 882 * J - 2423 * K, A - 28 * F + 84 * G - 329 * H + 882 * I - 2423 * J + 6048 * K, -28 * E + 84 * F - 329 * G + 882 * H - 2423 * I + 6048 * J - 14415 * K, -28 * D + 84 * E - 329 * F + 882 * G - 2423 * H + 6048 * I - 14415 * J + 34272 * K, -28 * C + 84 * D - 329 * E + 882 * F - 2423 * G + 6048 * H - 14415 * I + 34272 * J - 75962 * K, -28 * B + 84 * C - 329 * D + 882 * E - 2423 * F + 6048 * G - 14415 * H + 34272 * I - 75962 * J + 174420 * K], ![H, G - 36 * K, F - 36 * J + 8 * K, E - 36 * I + 8 * J - 312 * K, D - 36 * H + 8 * I - 312 * J + 103 * K, C - 36 * G + 8 * H - 312 * I + 103 * J - 1890 * K, B - 36 * F + 8 * G - 312 * H + 103 * I - 1890 * J + 817 * K, A - 36 * E + 8 * F - 312 * G + 103 * H - 1890 * I + 817 * J - 9792 * K, -36 * D + 8 * E - 312 * F + 103 * G - 1890 * H + 817 * I - 9792 * J + 5169 * K, -36 * C + 8 * D - 312 * E + 103 * F - 1890 * G + 817 * H - 9792 * I + 5169 * J - 46512 * K, -36 * B + 8 * C - 312 * D + 103 * E - 1890 * F + 817 * G - 9792 * H + 5169 * I - 46512 * J + 28690 * K], ![I, H + 9 * K, G + 9 * J - 45 * K, F + 9 * I - 45 * J + 107 * K, E + 9 * H - 45 * I + 107 * J - 420 * K, D + 9 * G - 45 * H + 107 * I - 420 * J + 796 * K, C + 9 * F - 45 * G + 107 * H - 420 * I + 796 * J - 2700 * K, B + 9 * E - 45 * F + 107 * G - 420 * H + 796 * I - 2700 * J + 4777 * K, A + 9 * D - 45 * E + 107 * F - 420 * G + 796 * H - 2700 * I + 4777 * J - 14688 * K, 9 * C - 45 * D + 107 * E - 420 * F + 796 * G - 2700 * H + 4777 * I - 14688 * J + 25365 * K, 9 * B - 45 * C + 107 * D - 420 * E + 796 * F - 2700 * G + 4777 * H - 14688 * I + 25365 * J - 72675 * K], ![J, I + 10 * K, H + 10 * J - K, G + 10 * I - J + 65 * K, F + 10 * H - I + 65 * J - 13 * K, E + 10 * G - H + 65 * I - 13 * J + 350 * K, D + 10 * F - G + 65 * H - 13 * I + 350 * J - 104 * K, C + 10 * E - F + 65 * G - 13 * H + 350 * I - 104 * J + 1700 * K, B + 10 * D - E + 65 * F - 13 * G + 350 * H - 104 * I + 1700 * J - 663 * K, A + 10 * C - D + 65 * E - 13 * F + 350 * G - 104 * H + 1700 * I - 663 * J + 7752 * K, 10 * B - C + 65 * D - 13 * E + 350 * F - 104 * G + 1700 * H - 663 * I + 7752 * J - 3705 * K], ![K, J - K, I - J + 11 * K, H - I + 11 * J - 12 * K, G - H + 11 * I - 12 * J + 77 * K, F - G + 11 * H - 12 * I + 77 * J - 90 * K, E - F + 11 * G - 12 * H + 77 * I - 90 * J + 440 * K, D - E + 11 * F - 12 * G + 77 * H - 90 * I + 440 * J - 544 * K, C - D + 11 * E - 12 * F + 77 * G - 90 * H + 440 * I - 544 * J + 2244 * K, B - C + 11 * D - 12 * E + 77 * F - 90 * G + 440 * H - 544 * I + 2244 * J - 2907 * K, A - B + 11 * C - 12 * D + 77 * E - 90 * F + 440 * G - 544 * H + 2244 * I - 2907 * J + 10659 * K]])

def P76 : Matrix (Fin 11) (Fin 11) ℤ := (Matrix.of ![![1, -2, 4, -8, 16, -32, 64, -128, 256, -512, 1024], ![0, 1, -4, 12, -32, 80, -192, 448, -1024, 2304, -5120], ![0, 0, 1, -6, 24, -80, 240, -672, 1792, -4608, 11520], ![0, 0, 0, 1, -8, 40, -160, 560, -1792, 5376, -15360], ![0, 0, 0, 0, 1, -10, 60, -280, 1120, -4032, 13440], ![0, 0, 0, 0, 0, 1, -12, 84, -448, 2016, -8064], ![0, 0, 0, 0, 0, 0, 1, -14, 112, -672, 3360], ![0, 0, 0, 0, 0, 0, 0, 1, -16, 144, -960], ![0, 0, 0, 0, 0, 0, 0, 0, 1, -18, 180], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -20], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]])

def T76 : ∀ A B C D E F G H I J K : ℤ, Matrix (Fin 11) (Fin 11) ℤ := fun A B C D E F G H I J K => (Matrix.of ![![A + 2 * B + 4 * C + 8 * D + 16 * E + 32 * F + 64 * G + 128 * H + 256 * I + 512 * J + 1024 * K, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![B + 4 * C + 12 * D + 32 * E + 80 * F + 192 * G + 448 * H + 1024 * I + 2304 * J + 5120 * K, A + 2 * B + 4 * C + 8 * D + 16 * E + 32 * F + 64 * G + 128 * H + 256 * I + 512 * J + 1024 * K, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![C + 6 * D + 24 * E + 80 * F + 240 * G + 672 * H + 1792 * I + 4608 * J + 11520 * K, B + 4 * C + 12 * D + 32 * E + 80 * F + 192 * G + 448 * H + 1024 * I + 2304 * J + 5120 * K, A + 2 * B + 4 * C + 8 * D + 16 * E + 32 * F + 64 * G + 128 * H + 256 * I + 512 * J + 1024 * K, 0, 0, 0, 0, 0, 0, 0, 0], ![D + 8 * E + 40 * F + 160 * G + 560 * H + 1792 * I + 5376 * J + 15360 * K, C + 6 * D + 24 * E + 80 * F + 240 * G + 672 * H + 1792 * I + 4608 * J + 11520 * K, B + 4 * C + 12 * D + 32 * E + 80 * F + 192 * G + 448 * H + 1024 * I + 2304 * J + 5120 * K, A + 2 * B + 4 * C + 8 * D + 16 * E + 32 * F + 64 * G + 128 * H + 256 * I + 512 * J + 1024 * K, 0, 0, 0, 0, 0, 0, 0], ![E + 10 * F + 60 * G + 280 * H + 1120 * I + 4032 * J + 13440 * K, D + 8 * E + 40 * F + 160 * G + 560 * H + 1792 * I + 5376 * J + 15360 * K, C + 6 * D + 24 * E + 80 * F + 240 * G + 672 * H + 1792 * I + 4608 * J + 11520 * K, B + 4 * C + 12 * D + 32 * E + 80 * F + 192 * G + 448 * H + 1024 * I + 2304 * J + 5120 * K, A + 2 * B + 4 * C + 8 * D + 16 * E + 32 * F + 64 * G + 128 * H + 256 * I + 512 * J + 1024 * K, 0, 0, 0, 0, 0, 0], ![F + 12 * G + 84 * H + 448 * I + 2016 * J + 8064 * K, E + 10 * F + 60 * G + 280 * H + 1120 * I + 4032 * J + 13440 * K, D + 8 * E + 40 * F + 160 * G + 560 * H + 1792 * I + 5376 * J + 15360 * K, C + 6 * D + 24 * E + 80 * F + 240 * G + 672 * H + 1792 * I + 4608 * J + 11520 * K, B + 4 * C + 12 * D + 32 * E + 80 * F + 192 * G + 448 * H + 1024 * I + 2304 * J + 5120 * K, A + 2 * B + 4 * C + 8 * D + 16 * E + 32 * F + 64 * G + 128 * H + 256 * I + 512 * J + 1024 * K, 0, 0, 0, 0, 0], ![G + 14 * H + 112 * I + 672 * J + 3360 * K, F + 12 * G + 84 * H + 448 * I + 2016 * J + 8064 * K, E + 10 * F + 60 * G + 280 * H + 1120 * I + 4032 * J + 13440 * K, D + 8 * E + 40 * F + 160 * G + 560 * H + 1792 * I + 5376 * J + 15360 * K, C + 6 * D + 24 * E + 80 * F + 240 * G + 672 * H + 1792 * I + 4608 * J + 11520 * K, B + 4 * C + 12 * D + 32 * E + 80 * F + 192 * G + 448 * H + 1024 * I + 2304 * J + 5120 * K, A + 2 * B + 4 * C + 8 * D + 16 * E + 32 * F + 64 * G + 128 * H + 256 * I + 512 * J + 1024 * K, 0, 0, 0, 0], ![H + 16 * I + 144 * J + 960 * K, G + 14 * H + 112 * I + 672 * J + 3360 * K, F + 12 * G + 84 * H + 448 * I + 2016 * J + 8064 * K, E + 10 * F + 60 * G + 280 * H + 1120 * I + 4032 * J + 13440 * K, D + 8 * E + 40 * F + 160 * G + 560 * H + 1792 * I + 5376 * J + 15360 * K, C + 6 * D + 24 * E + 80 * F + 240 * G + 672 * H + 1792 * I + 4608 * J + 11520 * K, B + 4 * C + 12 * D + 32 * E + 80 * F + 192 * G + 448 * H + 1024 * I + 2304 * J + 5120 * K, A + 2 * B + 4 * C + 8 * D + 16 * E + 32 * F + 64 * G + 128 * H + 256 * I + 512 * J + 1024 * K, 0, 0, 0], ![I + 18 * J + 180 * K, H + 16 * I + 144 * J + 960 * K, G + 14 * H + 112 * I + 672 * J + 3360 * K, F + 12 * G + 84 * H + 448 * I + 2016 * J + 8064 * K, E + 10 * F + 60 * G + 280 * H + 1120 * I + 4032 * J + 13440 * K, D + 8 * E + 40 * F + 160 * G + 560 * H + 1792 * I + 5376 * J + 15360 * K, C + 6 * D + 24 * E + 80 * F + 240 * G + 672 * H + 1792 * I + 4608 * J + 11520 * K, B + 4 * C + 12 * D + 32 * E + 80 * F + 192 * G + 448 * H + 1024 * I + 2304 * J + 5120 * K, A + 2 * B + 4 * C + 8 * D + 16 * E + 32 * F + 64 * G + 128 * H + 256 * I + 512 * J + 1024 * K, 0, 0], ![J + 20 * K, I + 18 * J + 180 * K, H + 16 * I + 144 * J + 960 * K, G + 14 * H + 112 * I + 672 * J + 3360 * K, F + 12 * G + 84 * H + 448 * I + 2016 * J + 8064 * K, E + 10 * F + 60 * G + 280 * H + 1120 * I + 4032 * J + 13440 * K, D + 8 * E + 40 * F + 160 * G + 560 * H + 1792 * I + 5376 * J + 15360 * K, C + 6 * D + 24 * E + 80 * F + 240 * G + 672 * H + 1792 * I + 4608 * J + 11520 * K, B + 4 * C + 12 * D + 32 * E + 80 * F + 192 * G + 448 * H + 1024 * I + 2304 * J + 5120 * K, A + 2 * B + 4 * C + 8 * D + 16 * E + 32 * F + 64 * G + 128 * H + 256 * I + 512 * J + 1024 * K, 0], ![K, J + 20 * K, I + 18 * J + 180 * K, H + 16 * I + 144 * J + 960 * K, G + 14 * H + 112 * I + 672 * J + 3360 * K, F + 12 * G + 84 * H + 448 * I + 2016 * J + 8064 * K, E + 10 * F + 60 * G + 280 * H + 1120 * I + 4032 * J + 13440 * K, D + 8 * E + 40 * F + 160 * G + 560 * H + 1792 * I + 5376 * J + 15360 * K, C + 6 * D + 24 * E + 80 * F + 240 * G + 672 * H + 1792 * I + 4608 * J + 11520 * K, B + 4 * C + 12 * D + 32 * E + 80 * F + 192 * G + 448 * H + 1024 * I + 2304 * J + 5120 * K, A + 2 * B + 4 * C + 8 * D + 16 * E + 32 * F + 64 * G + 128 * H + 256 * I + 512 * J + 1024 * K]])

def Q76 : ∀ A B C D E F G H I J K : ℤ, Matrix (Fin 11) (Fin 11) ℤ := fun A B C D E F G H I J K => (Matrix.of ![![0, -89 * K, -89 * J - 1603 * K, -89 * I - 1425 * J - 12821 * K, -89 * H - 1247 * I - 9971 * J - 59844 * K, -89 * G - 1069 * H - 7477 * I - 39902 * J - 179477 * K, -89 * F - 891 * G - 5339 * H - 24948 * I - 99673 * J - 359194 * K, -89 * E - 713 * F - 3557 * G - 14270 * H - 49777 * I - 159848 * J - 477880 * K, -89 * D - 535 * E - 2131 * F - 7156 * G - 21237 * H - 60294 * I - 158184 * J - 414144 * K, -89 * C - 357 * D - 1061 * E - 2894 * F - 6925 * G - 17820 * H - 37596 * I - 97776 * J - 187524 * K, -89 * B - 179 * C - 347 * D - 772 * E - 1137 * F - 3970 * G - 1956 * H - 22584 * I + 8028 * J - 125517 * K], ![0, 490 * K, 490 * J + 8725 * K, 490 * I + 7745 * J + 69105 * K, 490 * H + 6765 * I + 53615 * J + 319093 * K, 490 * G + 5785 * H + 40085 * I + 211863 * J + 947620 * K, 490 * F + 4805 * G + 28515 * H + 131693 * I + 523894 * J + 1873931 * K, 490 * E + 3825 * F + 18905 * G + 74663 * H + 260508 * I + 826143 * J + 2477896 * K, 490 * D + 2845 * E + 11255 * F + 36853 * G + 111182 * H + 305127 * I + 825610 * J + 2075544 * K, 490 * C + 1865 * D + 5565 * E + 14343 * F + 37476 * G + 82763 * H + 215356 * I + 424324 * J + 1136376 * K, 490 * B + 885 * C + 1835 * D + 3213 * E + 8790 * F + 7811 * G + 49830 * H - 6388 * I + 287728 * J - 220786 * K], ![0, -1225 * K, -1225 * J - 21545 * K, -1225 * I - 19095 * J - 168580 * K, -1225 * H - 16645 * I - 130390 * J - 769045 * K, -1225 * G - 14195 * H - 97100 * I - 508265 * J - 2256942 * K, -1225 * F - 11745 * G - 68710 * H - 314065 * I - 1240412 * J - 4410116 * K, -1225 * E - 9295 * F - 45220 * G - 176645 * H - 612282 * I - 1929292 * J - 5768217 * K, -1225 * D - 6845 * E - 26630 * F - 86205 * G - 258992 * H - 704728 * I - 1909633 * J - 4758710 * K, -1225 * C - 4395 * D - 12940 * E - 32945 * F - 86582 * G - 186744 * H - 500177 * I - 939444 * J - 2661056 * K, -1225 * B - 1945 * C - 4150 * D - 7065 * E - 20692 * F - 13580 * G - 126689 * H + 60910 * I - 782168 * J + 859763 * K], ![0, 1835 * K, 1835 * J + 31840 * K, 1835 * I + 28170 * J + 245320 * K, 1835 * H + 24500 * I + 188980 * J + 1103990 * K, 1835 * G + 20830 * H + 139980 * I + 726030 * J + 3192950 * K, 1835 * F + 17160 * G + 98320 * H + 446070 * I + 1740890 * J + 6170418 * K, 1835 * E + 13490 * F + 64000 * G + 249430 * H + 848750 * I + 2688638 * J + 7915228 * K, 1835 * D + 9820 * E + 37020 * F + 121430 * G + 349890 * H + 991138 * I + 2537952 * J + 6687167 * K, 1835 * C + 6150 * D + 17380 * E + 47390 * F + 107030 * G + 291358 * H + 555676 * I + 1611263 * J + 2674776 * K, 1835 * B + 2480 * C + 5080 * D + 12630 * E + 12250 * F + 77298 * G - 27040 * H + 499911 * I - 547750 * J + 2955567 * K], ![0, -1835 * K, -1835 * J - 31230 * K, -1835 * I - 27560 * J - 236245 * K, -1835 * H - 23890 * I - 181125 * J - 1045400 * K, -1835 * G - 20220 * H - 133345 * I - 683150 * J - 2975185 * K, -1835 * F - 16550 * G - 92905 * H - 416460 * I - 1608885 * J - 5669940 * K, -1835 * E - 12880 * F - 59805 * G - 230650 * H - 775965 * I - 2452170 * J - 7155882 * K, -1835 * D - 9210 * E - 34045 * F - 111040 * G - 314665 * H - 900240 * I - 2251542 * J - 6058848 * K, -1835 * C - 5540 * D - 15625 * E - 42950 * F - 92585 * G - 270910 * H - 451062 * I - 1555764 * J - 2002957 * K, -1835 * B - 1870 * C - 4545 * D - 11700 * E - 6685 * F - 85740 * G + 90758 * H - 653640 * I + 1108571 * J - 4285485 * K], ![0, 1288 * K, 1288 * J + 21293 * K, 1288 * I + 18717 * J + 157632 * K, 1288 * H + 16141 * I + 120198 * J + 682395 * K, 1288 * G + 13565 * H + 87916 * I + 441999 * J + 1910490 * K, 1288 * F + 10989 * G + 60786 * H + 266167 * I + 1026492 * J + 3564955 * K, 1288 * E + 8413 * F + 38808 * G + 144595 * H + 494158 * I + 1511971 * J + 4504822 * K, 1288 * D + 5837 * E + 21982 * F + 66979 * G + 204968 * H + 523655 * I + 1480880 * J + 3457770 * K, 1288 * C + 3261 * D + 10308 * E + 23015 * F + 71010 * G + 113719 * H + 433570 * I + 496010 * J + 2393580 * K, 1288 * B + 685 * C + 3786 * D + 2399 * E + 24980 * F - 28301 * G + 206132 * H - 371130 * I + 1401560 * J - 2709117 * K], ![0, -644 * K, -644 * J - 10276 * K, -644 * I - 8988 * J - 73879 * K, -644 * H - 7700 * I - 55903 * J - 311562 * K, -644 * G - 6412 * H - 40503 * I - 199756 * J - 854821 * K, -644 * F - 5124 * G - 27679 * H - 118750 * I - 455309 * J - 1560428 * K, -644 * E - 3836 * F - 17431 * G - 63392 * H - 217809 * I - 649810 * J - 1966525 * K, -644 * D - 2548 * E - 9759 * F - 28530 * G - 91025 * H - 214192 * I - 666905 * J - 1373776 * K, -644 * C - 1260 * D - 4663 * E - 9012 * F - 33965 * G - 32142 * H - 238521 * I - 39966 * J - 1478662 * K, -644 * B + 28 * C - 2143 * D + 314 * E - 15941 * F + 35788 * G - 174237 * H + 437076 * I - 1398730 * J + 3310404 * K], ![0, 228 * K, 228 * J + 3496 * K, 228 * I + 3040 * J + 24024 * K, 228 * H + 2584 * I + 17944 * J + 98609 * K, 228 * G + 2128 * H + 12776 * I + 62721 * J + 261800 * K, 228 * F + 1672 * G + 8520 * H + 37169 * I + 136358 * J + 476443 * K, 228 * E + 1216 * F + 5176 * G + 20129 * H + 62020 * I + 203727 * J + 554894 * K, 228 * D + 760 * E + 2744 * F + 9777 * G + 21762 * H + 79687 * I + 147440 * J + 528871 * K, 228 * C + 304 * D + 1224 * E + 4289 * F + 2208 * G + 36163 * H - 11934 * I + 233991 * J - 145806 * K, 228 * B - 152 * C + 616 * D + 1841 * E - 6370 * F + 31747 * G - 84260 * H + 257859 * I - 613788 * J + 1596170 * K], ![0, -57 * K, -57 * J - 807 * K, -57 * I - 693 * J - 5213 * K, -57 * H - 579 * I - 3827 * J - 20684 * K, -57 * G - 465 * H - 2669 * I - 13030 * J - 52668 * K, -57 * F - 351 * G - 1739 * H - 7692 * I - 26608 * J - 96580 * K, -57 * E - 237 * F - 1037 * G - 4214 * H - 11224 * I - 43364 * J - 97449 * K, -57 * D - 123 * E - 563 * F - 2140 * G - 2796 * H - 20916 * I - 10721 * J - 151504 * K, -57 * C - 9 * D - 317 * E - 1014 * F + 1484 * G - 15324 * H + 31111 * I - 130062 * J + 260451 * K, -57 * B + 105 * C - 299 * D - 380 * E + 3512 * F - 18292 * G + 61759 * H - 192284 * I + 520575 * J - 1362513 * K], ![0, 10 * K, 10 * J + 113 * K, 10 * I + 93 * J + 697 * K, 10 * H + 73 * I + 511 * J + 2533 * K, 10 * G + 53 * H + 365 * I + 1511 * J + 6600 * K, 10 * F + 33 * G + 259 * H + 781 * I + 3578 * J + 10252 * K, 10 * E + 13 * F + 193 * G + 263 * H + 2016 * I + 3096 * J + 16236 * K, 10 * D - 7 * E + 167 * F - 123 * G + 1490 * H - 936 * I + 10044 * J - 4961 * K, 10 * C - 27 * D + 181 * E - 457 * F + 1736 * G - 3916 * H + 11916 * I - 25049 * J + 68298 * K, 10 * B - 47 * C + 235 * D - 819 * E + 2650 * F - 7388 * G + 19748 * H - 48881 * I + 118396 * J - 273795 * K], ![0, -K, -J - 7 * K, -I - 5 * J - 46 * K, -H - 3 * I - 36 * J - 125 * K, -G - H - 30 * I - 53 * J - 452 * K, -F + G - 28 * H + 7 * I - 346 * J - 108 * K, -E + 3 * F - 30 * G + 63 * H - 360 * I + 584 * J - 2864 * K, -D + 5 * E - 36 * F + 123 * G - 486 * H + 1304 * I - 4032 * J + 9468 * K, -C + 7 * D - 46 * E + 195 * F - 732 * G + 2276 * H - 6640 * I + 17532 * J - 44885 * K, -B + 9 * C - 60 * D + 287 * E - 1122 * F + 3740 * G - 11192 * H + 30812 * I - 79949 * J + 197833 * K]])

def F76 : ℤ →+* ZMod 23 := Int.castRingHom (ZMod 23)

theorem S76 {β : Type} [AddCommMonoid β] (f : Fin 11 → β) : (∑ k, f k) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 := by
  simp [Finset.sum_fin_eq_sum_range, Finset.sum_range_succ]

theorem R76 {β : Type} [CommMonoid β] (f : Fin 11 → β) : (∏ k, f k) = f 0 * f 1 * f 2 * f 3 * f 4 * f 5 * f 6 * f 7 * f 8 * f 9 * f 10 := by
  simp [Finset.prod_fin_eq_prod_range, Finset.prod_range_succ]

theorem E760000 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 0 0 = (P76 * T76 A B C D E F G H I J K) 0 0 + 23 * Q76 A B C D E F G H I J K 0 0 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760001 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 0 1 = (P76 * T76 A B C D E F G H I J K) 0 1 + 23 * Q76 A B C D E F G H I J K 0 1 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760002 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 0 2 = (P76 * T76 A B C D E F G H I J K) 0 2 + 23 * Q76 A B C D E F G H I J K 0 2 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760003 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 0 3 = (P76 * T76 A B C D E F G H I J K) 0 3 + 23 * Q76 A B C D E F G H I J K 0 3 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760004 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 0 4 = (P76 * T76 A B C D E F G H I J K) 0 4 + 23 * Q76 A B C D E F G H I J K 0 4 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760005 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 0 5 = (P76 * T76 A B C D E F G H I J K) 0 5 + 23 * Q76 A B C D E F G H I J K 0 5 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760006 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 0 6 = (P76 * T76 A B C D E F G H I J K) 0 6 + 23 * Q76 A B C D E F G H I J K 0 6 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760007 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 0 7 = (P76 * T76 A B C D E F G H I J K) 0 7 + 23 * Q76 A B C D E F G H I J K 0 7 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760008 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 0 8 = (P76 * T76 A B C D E F G H I J K) 0 8 + 23 * Q76 A B C D E F G H I J K 0 8 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760009 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 0 9 = (P76 * T76 A B C D E F G H I J K) 0 9 + 23 * Q76 A B C D E F G H I J K 0 9 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760010 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 0 10 = (P76 * T76 A B C D E F G H I J K) 0 10 + 23 * Q76 A B C D E F G H I J K 0 10 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760100 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 1 0 = (P76 * T76 A B C D E F G H I J K) 1 0 + 23 * Q76 A B C D E F G H I J K 1 0 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760101 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 1 1 = (P76 * T76 A B C D E F G H I J K) 1 1 + 23 * Q76 A B C D E F G H I J K 1 1 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760102 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 1 2 = (P76 * T76 A B C D E F G H I J K) 1 2 + 23 * Q76 A B C D E F G H I J K 1 2 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760103 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 1 3 = (P76 * T76 A B C D E F G H I J K) 1 3 + 23 * Q76 A B C D E F G H I J K 1 3 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760104 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 1 4 = (P76 * T76 A B C D E F G H I J K) 1 4 + 23 * Q76 A B C D E F G H I J K 1 4 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760105 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 1 5 = (P76 * T76 A B C D E F G H I J K) 1 5 + 23 * Q76 A B C D E F G H I J K 1 5 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760106 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 1 6 = (P76 * T76 A B C D E F G H I J K) 1 6 + 23 * Q76 A B C D E F G H I J K 1 6 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760107 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 1 7 = (P76 * T76 A B C D E F G H I J K) 1 7 + 23 * Q76 A B C D E F G H I J K 1 7 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760108 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 1 8 = (P76 * T76 A B C D E F G H I J K) 1 8 + 23 * Q76 A B C D E F G H I J K 1 8 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760109 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 1 9 = (P76 * T76 A B C D E F G H I J K) 1 9 + 23 * Q76 A B C D E F G H I J K 1 9 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760110 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 1 10 = (P76 * T76 A B C D E F G H I J K) 1 10 + 23 * Q76 A B C D E F G H I J K 1 10 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760200 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 2 0 = (P76 * T76 A B C D E F G H I J K) 2 0 + 23 * Q76 A B C D E F G H I J K 2 0 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760201 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 2 1 = (P76 * T76 A B C D E F G H I J K) 2 1 + 23 * Q76 A B C D E F G H I J K 2 1 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760202 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 2 2 = (P76 * T76 A B C D E F G H I J K) 2 2 + 23 * Q76 A B C D E F G H I J K 2 2 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760203 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 2 3 = (P76 * T76 A B C D E F G H I J K) 2 3 + 23 * Q76 A B C D E F G H I J K 2 3 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760204 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 2 4 = (P76 * T76 A B C D E F G H I J K) 2 4 + 23 * Q76 A B C D E F G H I J K 2 4 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760205 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 2 5 = (P76 * T76 A B C D E F G H I J K) 2 5 + 23 * Q76 A B C D E F G H I J K 2 5 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760206 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 2 6 = (P76 * T76 A B C D E F G H I J K) 2 6 + 23 * Q76 A B C D E F G H I J K 2 6 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760207 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 2 7 = (P76 * T76 A B C D E F G H I J K) 2 7 + 23 * Q76 A B C D E F G H I J K 2 7 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760208 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 2 8 = (P76 * T76 A B C D E F G H I J K) 2 8 + 23 * Q76 A B C D E F G H I J K 2 8 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760209 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 2 9 = (P76 * T76 A B C D E F G H I J K) 2 9 + 23 * Q76 A B C D E F G H I J K 2 9 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760210 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 2 10 = (P76 * T76 A B C D E F G H I J K) 2 10 + 23 * Q76 A B C D E F G H I J K 2 10 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760300 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 3 0 = (P76 * T76 A B C D E F G H I J K) 3 0 + 23 * Q76 A B C D E F G H I J K 3 0 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760301 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 3 1 = (P76 * T76 A B C D E F G H I J K) 3 1 + 23 * Q76 A B C D E F G H I J K 3 1 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760302 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 3 2 = (P76 * T76 A B C D E F G H I J K) 3 2 + 23 * Q76 A B C D E F G H I J K 3 2 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760303 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 3 3 = (P76 * T76 A B C D E F G H I J K) 3 3 + 23 * Q76 A B C D E F G H I J K 3 3 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760304 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 3 4 = (P76 * T76 A B C D E F G H I J K) 3 4 + 23 * Q76 A B C D E F G H I J K 3 4 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760305 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 3 5 = (P76 * T76 A B C D E F G H I J K) 3 5 + 23 * Q76 A B C D E F G H I J K 3 5 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760306 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 3 6 = (P76 * T76 A B C D E F G H I J K) 3 6 + 23 * Q76 A B C D E F G H I J K 3 6 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760307 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 3 7 = (P76 * T76 A B C D E F G H I J K) 3 7 + 23 * Q76 A B C D E F G H I J K 3 7 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760308 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 3 8 = (P76 * T76 A B C D E F G H I J K) 3 8 + 23 * Q76 A B C D E F G H I J K 3 8 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760309 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 3 9 = (P76 * T76 A B C D E F G H I J K) 3 9 + 23 * Q76 A B C D E F G H I J K 3 9 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760310 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 3 10 = (P76 * T76 A B C D E F G H I J K) 3 10 + 23 * Q76 A B C D E F G H I J K 3 10 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760400 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 4 0 = (P76 * T76 A B C D E F G H I J K) 4 0 + 23 * Q76 A B C D E F G H I J K 4 0 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760401 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 4 1 = (P76 * T76 A B C D E F G H I J K) 4 1 + 23 * Q76 A B C D E F G H I J K 4 1 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760402 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 4 2 = (P76 * T76 A B C D E F G H I J K) 4 2 + 23 * Q76 A B C D E F G H I J K 4 2 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760403 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 4 3 = (P76 * T76 A B C D E F G H I J K) 4 3 + 23 * Q76 A B C D E F G H I J K 4 3 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760404 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 4 4 = (P76 * T76 A B C D E F G H I J K) 4 4 + 23 * Q76 A B C D E F G H I J K 4 4 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760405 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 4 5 = (P76 * T76 A B C D E F G H I J K) 4 5 + 23 * Q76 A B C D E F G H I J K 4 5 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760406 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 4 6 = (P76 * T76 A B C D E F G H I J K) 4 6 + 23 * Q76 A B C D E F G H I J K 4 6 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760407 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 4 7 = (P76 * T76 A B C D E F G H I J K) 4 7 + 23 * Q76 A B C D E F G H I J K 4 7 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760408 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 4 8 = (P76 * T76 A B C D E F G H I J K) 4 8 + 23 * Q76 A B C D E F G H I J K 4 8 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760409 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 4 9 = (P76 * T76 A B C D E F G H I J K) 4 9 + 23 * Q76 A B C D E F G H I J K 4 9 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760410 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 4 10 = (P76 * T76 A B C D E F G H I J K) 4 10 + 23 * Q76 A B C D E F G H I J K 4 10 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760500 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 5 0 = (P76 * T76 A B C D E F G H I J K) 5 0 + 23 * Q76 A B C D E F G H I J K 5 0 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760501 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 5 1 = (P76 * T76 A B C D E F G H I J K) 5 1 + 23 * Q76 A B C D E F G H I J K 5 1 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760502 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 5 2 = (P76 * T76 A B C D E F G H I J K) 5 2 + 23 * Q76 A B C D E F G H I J K 5 2 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760503 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 5 3 = (P76 * T76 A B C D E F G H I J K) 5 3 + 23 * Q76 A B C D E F G H I J K 5 3 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760504 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 5 4 = (P76 * T76 A B C D E F G H I J K) 5 4 + 23 * Q76 A B C D E F G H I J K 5 4 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760505 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 5 5 = (P76 * T76 A B C D E F G H I J K) 5 5 + 23 * Q76 A B C D E F G H I J K 5 5 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760506 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 5 6 = (P76 * T76 A B C D E F G H I J K) 5 6 + 23 * Q76 A B C D E F G H I J K 5 6 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760507 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 5 7 = (P76 * T76 A B C D E F G H I J K) 5 7 + 23 * Q76 A B C D E F G H I J K 5 7 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760508 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 5 8 = (P76 * T76 A B C D E F G H I J K) 5 8 + 23 * Q76 A B C D E F G H I J K 5 8 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760509 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 5 9 = (P76 * T76 A B C D E F G H I J K) 5 9 + 23 * Q76 A B C D E F G H I J K 5 9 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760510 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 5 10 = (P76 * T76 A B C D E F G H I J K) 5 10 + 23 * Q76 A B C D E F G H I J K 5 10 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760600 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 6 0 = (P76 * T76 A B C D E F G H I J K) 6 0 + 23 * Q76 A B C D E F G H I J K 6 0 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760601 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 6 1 = (P76 * T76 A B C D E F G H I J K) 6 1 + 23 * Q76 A B C D E F G H I J K 6 1 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760602 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 6 2 = (P76 * T76 A B C D E F G H I J K) 6 2 + 23 * Q76 A B C D E F G H I J K 6 2 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760603 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 6 3 = (P76 * T76 A B C D E F G H I J K) 6 3 + 23 * Q76 A B C D E F G H I J K 6 3 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760604 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 6 4 = (P76 * T76 A B C D E F G H I J K) 6 4 + 23 * Q76 A B C D E F G H I J K 6 4 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760605 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 6 5 = (P76 * T76 A B C D E F G H I J K) 6 5 + 23 * Q76 A B C D E F G H I J K 6 5 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760606 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 6 6 = (P76 * T76 A B C D E F G H I J K) 6 6 + 23 * Q76 A B C D E F G H I J K 6 6 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760607 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 6 7 = (P76 * T76 A B C D E F G H I J K) 6 7 + 23 * Q76 A B C D E F G H I J K 6 7 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760608 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 6 8 = (P76 * T76 A B C D E F G H I J K) 6 8 + 23 * Q76 A B C D E F G H I J K 6 8 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760609 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 6 9 = (P76 * T76 A B C D E F G H I J K) 6 9 + 23 * Q76 A B C D E F G H I J K 6 9 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760610 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 6 10 = (P76 * T76 A B C D E F G H I J K) 6 10 + 23 * Q76 A B C D E F G H I J K 6 10 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760700 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 7 0 = (P76 * T76 A B C D E F G H I J K) 7 0 + 23 * Q76 A B C D E F G H I J K 7 0 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760701 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 7 1 = (P76 * T76 A B C D E F G H I J K) 7 1 + 23 * Q76 A B C D E F G H I J K 7 1 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760702 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 7 2 = (P76 * T76 A B C D E F G H I J K) 7 2 + 23 * Q76 A B C D E F G H I J K 7 2 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760703 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 7 3 = (P76 * T76 A B C D E F G H I J K) 7 3 + 23 * Q76 A B C D E F G H I J K 7 3 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760704 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 7 4 = (P76 * T76 A B C D E F G H I J K) 7 4 + 23 * Q76 A B C D E F G H I J K 7 4 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760705 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 7 5 = (P76 * T76 A B C D E F G H I J K) 7 5 + 23 * Q76 A B C D E F G H I J K 7 5 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760706 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 7 6 = (P76 * T76 A B C D E F G H I J K) 7 6 + 23 * Q76 A B C D E F G H I J K 7 6 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760707 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 7 7 = (P76 * T76 A B C D E F G H I J K) 7 7 + 23 * Q76 A B C D E F G H I J K 7 7 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760708 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 7 8 = (P76 * T76 A B C D E F G H I J K) 7 8 + 23 * Q76 A B C D E F G H I J K 7 8 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760709 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 7 9 = (P76 * T76 A B C D E F G H I J K) 7 9 + 23 * Q76 A B C D E F G H I J K 7 9 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760710 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 7 10 = (P76 * T76 A B C D E F G H I J K) 7 10 + 23 * Q76 A B C D E F G H I J K 7 10 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760800 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 8 0 = (P76 * T76 A B C D E F G H I J K) 8 0 + 23 * Q76 A B C D E F G H I J K 8 0 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760801 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 8 1 = (P76 * T76 A B C D E F G H I J K) 8 1 + 23 * Q76 A B C D E F G H I J K 8 1 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760802 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 8 2 = (P76 * T76 A B C D E F G H I J K) 8 2 + 23 * Q76 A B C D E F G H I J K 8 2 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760803 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 8 3 = (P76 * T76 A B C D E F G H I J K) 8 3 + 23 * Q76 A B C D E F G H I J K 8 3 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760804 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 8 4 = (P76 * T76 A B C D E F G H I J K) 8 4 + 23 * Q76 A B C D E F G H I J K 8 4 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760805 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 8 5 = (P76 * T76 A B C D E F G H I J K) 8 5 + 23 * Q76 A B C D E F G H I J K 8 5 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760806 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 8 6 = (P76 * T76 A B C D E F G H I J K) 8 6 + 23 * Q76 A B C D E F G H I J K 8 6 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760807 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 8 7 = (P76 * T76 A B C D E F G H I J K) 8 7 + 23 * Q76 A B C D E F G H I J K 8 7 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760808 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 8 8 = (P76 * T76 A B C D E F G H I J K) 8 8 + 23 * Q76 A B C D E F G H I J K 8 8 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760809 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 8 9 = (P76 * T76 A B C D E F G H I J K) 8 9 + 23 * Q76 A B C D E F G H I J K 8 9 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760810 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 8 10 = (P76 * T76 A B C D E F G H I J K) 8 10 + 23 * Q76 A B C D E F G H I J K 8 10 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760900 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 9 0 = (P76 * T76 A B C D E F G H I J K) 9 0 + 23 * Q76 A B C D E F G H I J K 9 0 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760901 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 9 1 = (P76 * T76 A B C D E F G H I J K) 9 1 + 23 * Q76 A B C D E F G H I J K 9 1 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760902 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 9 2 = (P76 * T76 A B C D E F G H I J K) 9 2 + 23 * Q76 A B C D E F G H I J K 9 2 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760903 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 9 3 = (P76 * T76 A B C D E F G H I J K) 9 3 + 23 * Q76 A B C D E F G H I J K 9 3 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760904 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 9 4 = (P76 * T76 A B C D E F G H I J K) 9 4 + 23 * Q76 A B C D E F G H I J K 9 4 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760905 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 9 5 = (P76 * T76 A B C D E F G H I J K) 9 5 + 23 * Q76 A B C D E F G H I J K 9 5 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760906 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 9 6 = (P76 * T76 A B C D E F G H I J K) 9 6 + 23 * Q76 A B C D E F G H I J K 9 6 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760907 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 9 7 = (P76 * T76 A B C D E F G H I J K) 9 7 + 23 * Q76 A B C D E F G H I J K 9 7 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760908 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 9 8 = (P76 * T76 A B C D E F G H I J K) 9 8 + 23 * Q76 A B C D E F G H I J K 9 8 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760909 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 9 9 = (P76 * T76 A B C D E F G H I J K) 9 9 + 23 * Q76 A B C D E F G H I J K 9 9 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E760910 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 9 10 = (P76 * T76 A B C D E F G H I J K) 9 10 + 23 * Q76 A B C D E F G H I J K 9 10 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E761000 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 10 0 = (P76 * T76 A B C D E F G H I J K) 10 0 + 23 * Q76 A B C D E F G H I J K 10 0 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E761001 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 10 1 = (P76 * T76 A B C D E F G H I J K) 10 1 + 23 * Q76 A B C D E F G H I J K 10 1 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E761002 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 10 2 = (P76 * T76 A B C D E F G H I J K) 10 2 + 23 * Q76 A B C D E F G H I J K 10 2 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E761003 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 10 3 = (P76 * T76 A B C D E F G H I J K) 10 3 + 23 * Q76 A B C D E F G H I J K 10 3 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E761004 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 10 4 = (P76 * T76 A B C D E F G H I J K) 10 4 + 23 * Q76 A B C D E F G H I J K 10 4 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E761005 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 10 5 = (P76 * T76 A B C D E F G H I J K) 10 5 + 23 * Q76 A B C D E F G H I J K 10 5 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E761006 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 10 6 = (P76 * T76 A B C D E F G H I J K) 10 6 + 23 * Q76 A B C D E F G H I J K 10 6 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E761007 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 10 7 = (P76 * T76 A B C D E F G H I J K) 10 7 + 23 * Q76 A B C D E F G H I J K 10 7 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E761008 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 10 8 = (P76 * T76 A B C D E F G H I J K) 10 8 + 23 * Q76 A B C D E F G H I J K 10 8 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E761009 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 10 9 = (P76 * T76 A B C D E F G H I J K) 10 9 + 23 * Q76 A B C D E F G H I J K 10 9 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem E761010 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K * P76) 10 10 = (P76 * T76 A B C D E F G H I J K) 10 10 + 23 * Q76 A B C D E F G H I J K 10 10 := by
  intro A B C D E F G H I J K
  simp [M76, P76, T76, Q76, Matrix.mul_apply, S76] <;> ring

theorem C760 : ∀ A B C D E F G H I J K : ℤ, ∀ j : Fin 11, ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 0 j = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 0 j := by
  intro A B C D E F G H I J K j
  fin_cases j
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 0 0 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 0 0
    have h := congrArg F76 (E760000 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 0 1 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 0 1
    have h := congrArg F76 (E760001 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 0 2 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 0 2
    have h := congrArg F76 (E760002 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 0 3 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 0 3
    have h := congrArg F76 (E760003 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 0 4 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 0 4
    have h := congrArg F76 (E760004 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 0 5 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 0 5
    have h := congrArg F76 (E760005 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 0 6 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 0 6
    have h := congrArg F76 (E760006 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 0 7 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 0 7
    have h := congrArg F76 (E760007 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 0 8 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 0 8
    have h := congrArg F76 (E760008 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 0 9 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 0 9
    have h := congrArg F76 (E760009 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 0 10 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 0 10
    have h := congrArg F76 (E760010 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]

theorem C761 : ∀ A B C D E F G H I J K : ℤ, ∀ j : Fin 11, ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 1 j = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 1 j := by
  intro A B C D E F G H I J K j
  fin_cases j
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 1 0 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 1 0
    have h := congrArg F76 (E760100 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 1 1 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 1 1
    have h := congrArg F76 (E760101 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 1 2 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 1 2
    have h := congrArg F76 (E760102 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 1 3 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 1 3
    have h := congrArg F76 (E760103 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 1 4 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 1 4
    have h := congrArg F76 (E760104 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 1 5 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 1 5
    have h := congrArg F76 (E760105 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 1 6 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 1 6
    have h := congrArg F76 (E760106 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 1 7 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 1 7
    have h := congrArg F76 (E760107 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 1 8 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 1 8
    have h := congrArg F76 (E760108 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 1 9 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 1 9
    have h := congrArg F76 (E760109 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 1 10 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 1 10
    have h := congrArg F76 (E760110 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]

theorem C762 : ∀ A B C D E F G H I J K : ℤ, ∀ j : Fin 11, ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 2 j = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 2 j := by
  intro A B C D E F G H I J K j
  fin_cases j
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 2 0 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 2 0
    have h := congrArg F76 (E760200 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 2 1 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 2 1
    have h := congrArg F76 (E760201 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 2 2 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 2 2
    have h := congrArg F76 (E760202 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 2 3 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 2 3
    have h := congrArg F76 (E760203 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 2 4 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 2 4
    have h := congrArg F76 (E760204 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 2 5 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 2 5
    have h := congrArg F76 (E760205 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 2 6 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 2 6
    have h := congrArg F76 (E760206 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 2 7 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 2 7
    have h := congrArg F76 (E760207 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 2 8 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 2 8
    have h := congrArg F76 (E760208 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 2 9 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 2 9
    have h := congrArg F76 (E760209 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 2 10 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 2 10
    have h := congrArg F76 (E760210 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]

theorem C763 : ∀ A B C D E F G H I J K : ℤ, ∀ j : Fin 11, ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 3 j = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 3 j := by
  intro A B C D E F G H I J K j
  fin_cases j
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 3 0 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 3 0
    have h := congrArg F76 (E760300 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 3 1 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 3 1
    have h := congrArg F76 (E760301 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 3 2 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 3 2
    have h := congrArg F76 (E760302 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 3 3 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 3 3
    have h := congrArg F76 (E760303 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 3 4 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 3 4
    have h := congrArg F76 (E760304 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 3 5 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 3 5
    have h := congrArg F76 (E760305 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 3 6 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 3 6
    have h := congrArg F76 (E760306 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 3 7 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 3 7
    have h := congrArg F76 (E760307 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 3 8 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 3 8
    have h := congrArg F76 (E760308 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 3 9 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 3 9
    have h := congrArg F76 (E760309 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 3 10 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 3 10
    have h := congrArg F76 (E760310 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]

theorem C764 : ∀ A B C D E F G H I J K : ℤ, ∀ j : Fin 11, ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 4 j = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 4 j := by
  intro A B C D E F G H I J K j
  fin_cases j
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 4 0 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 4 0
    have h := congrArg F76 (E760400 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 4 1 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 4 1
    have h := congrArg F76 (E760401 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 4 2 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 4 2
    have h := congrArg F76 (E760402 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 4 3 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 4 3
    have h := congrArg F76 (E760403 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 4 4 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 4 4
    have h := congrArg F76 (E760404 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 4 5 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 4 5
    have h := congrArg F76 (E760405 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 4 6 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 4 6
    have h := congrArg F76 (E760406 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 4 7 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 4 7
    have h := congrArg F76 (E760407 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 4 8 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 4 8
    have h := congrArg F76 (E760408 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 4 9 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 4 9
    have h := congrArg F76 (E760409 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 4 10 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 4 10
    have h := congrArg F76 (E760410 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]

theorem C765 : ∀ A B C D E F G H I J K : ℤ, ∀ j : Fin 11, ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 5 j = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 5 j := by
  intro A B C D E F G H I J K j
  fin_cases j
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 5 0 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 5 0
    have h := congrArg F76 (E760500 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 5 1 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 5 1
    have h := congrArg F76 (E760501 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 5 2 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 5 2
    have h := congrArg F76 (E760502 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 5 3 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 5 3
    have h := congrArg F76 (E760503 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 5 4 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 5 4
    have h := congrArg F76 (E760504 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 5 5 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 5 5
    have h := congrArg F76 (E760505 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 5 6 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 5 6
    have h := congrArg F76 (E760506 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 5 7 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 5 7
    have h := congrArg F76 (E760507 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 5 8 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 5 8
    have h := congrArg F76 (E760508 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 5 9 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 5 9
    have h := congrArg F76 (E760509 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 5 10 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 5 10
    have h := congrArg F76 (E760510 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]

theorem C766 : ∀ A B C D E F G H I J K : ℤ, ∀ j : Fin 11, ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 6 j = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 6 j := by
  intro A B C D E F G H I J K j
  fin_cases j
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 6 0 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 6 0
    have h := congrArg F76 (E760600 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 6 1 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 6 1
    have h := congrArg F76 (E760601 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 6 2 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 6 2
    have h := congrArg F76 (E760602 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 6 3 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 6 3
    have h := congrArg F76 (E760603 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 6 4 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 6 4
    have h := congrArg F76 (E760604 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 6 5 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 6 5
    have h := congrArg F76 (E760605 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 6 6 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 6 6
    have h := congrArg F76 (E760606 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 6 7 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 6 7
    have h := congrArg F76 (E760607 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 6 8 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 6 8
    have h := congrArg F76 (E760608 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 6 9 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 6 9
    have h := congrArg F76 (E760609 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 6 10 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 6 10
    have h := congrArg F76 (E760610 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]

theorem C767 : ∀ A B C D E F G H I J K : ℤ, ∀ j : Fin 11, ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 7 j = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 7 j := by
  intro A B C D E F G H I J K j
  fin_cases j
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 7 0 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 7 0
    have h := congrArg F76 (E760700 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 7 1 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 7 1
    have h := congrArg F76 (E760701 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 7 2 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 7 2
    have h := congrArg F76 (E760702 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 7 3 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 7 3
    have h := congrArg F76 (E760703 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 7 4 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 7 4
    have h := congrArg F76 (E760704 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 7 5 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 7 5
    have h := congrArg F76 (E760705 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 7 6 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 7 6
    have h := congrArg F76 (E760706 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 7 7 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 7 7
    have h := congrArg F76 (E760707 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 7 8 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 7 8
    have h := congrArg F76 (E760708 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 7 9 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 7 9
    have h := congrArg F76 (E760709 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 7 10 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 7 10
    have h := congrArg F76 (E760710 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]

theorem C768 : ∀ A B C D E F G H I J K : ℤ, ∀ j : Fin 11, ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 8 j = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 8 j := by
  intro A B C D E F G H I J K j
  fin_cases j
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 8 0 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 8 0
    have h := congrArg F76 (E760800 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 8 1 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 8 1
    have h := congrArg F76 (E760801 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 8 2 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 8 2
    have h := congrArg F76 (E760802 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 8 3 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 8 3
    have h := congrArg F76 (E760803 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 8 4 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 8 4
    have h := congrArg F76 (E760804 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 8 5 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 8 5
    have h := congrArg F76 (E760805 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 8 6 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 8 6
    have h := congrArg F76 (E760806 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 8 7 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 8 7
    have h := congrArg F76 (E760807 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 8 8 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 8 8
    have h := congrArg F76 (E760808 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 8 9 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 8 9
    have h := congrArg F76 (E760809 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 8 10 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 8 10
    have h := congrArg F76 (E760810 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]

theorem C769 : ∀ A B C D E F G H I J K : ℤ, ∀ j : Fin 11, ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 9 j = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 9 j := by
  intro A B C D E F G H I J K j
  fin_cases j
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 9 0 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 9 0
    have h := congrArg F76 (E760900 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 9 1 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 9 1
    have h := congrArg F76 (E760901 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 9 2 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 9 2
    have h := congrArg F76 (E760902 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 9 3 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 9 3
    have h := congrArg F76 (E760903 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 9 4 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 9 4
    have h := congrArg F76 (E760904 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 9 5 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 9 5
    have h := congrArg F76 (E760905 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 9 6 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 9 6
    have h := congrArg F76 (E760906 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 9 7 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 9 7
    have h := congrArg F76 (E760907 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 9 8 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 9 8
    have h := congrArg F76 (E760908 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 9 9 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 9 9
    have h := congrArg F76 (E760909 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 9 10 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 9 10
    have h := congrArg F76 (E760910 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]

theorem C7610 : ∀ A B C D E F G H I J K : ℤ, ∀ j : Fin 11, ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 10 j = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 10 j := by
  intro A B C D E F G H I J K j
  fin_cases j
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 10 0 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 10 0
    have h := congrArg F76 (E761000 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 10 1 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 10 1
    have h := congrArg F76 (E761001 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 10 2 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 10 2
    have h := congrArg F76 (E761002 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 10 3 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 10 3
    have h := congrArg F76 (E761003 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 10 4 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 10 4
    have h := congrArg F76 (E761004 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 10 5 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 10 5
    have h := congrArg F76 (E761005 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 10 6 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 10 6
    have h := congrArg F76 (E761006 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 10 7 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 10 7
    have h := congrArg F76 (E761007 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 10 8 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 10 8
    have h := congrArg F76 (E761008 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 10 9 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 10 9
    have h := congrArg F76 (E761009 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
  · change ((M76 A B C D E F G H I J K).map F76 * P76.map F76) 10 10 = (P76.map F76 * (T76 A B C D E F G H I J K).map F76) 10 10
    have h := congrArg F76 (E761010 A B C D E F G H I J K)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    simp only [Matrix.map_apply]
    rw [h, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]

theorem Conj76 : ∀ A B C D E F G H I J K : ℤ, (M76 A B C D E F G H I J K).map F76 * P76.map F76 = P76.map F76 * (T76 A B C D E F G H I J K).map F76 := by
  intro A B C D E F G H I J K
  ext i j
  fin_cases i
  · exact C760 A B C D E F G H I J K j
  · exact C761 A B C D E F G H I J K j
  · exact C762 A B C D E F G H I J K j
  · exact C763 A B C D E F G H I J K j
  · exact C764 A B C D E F G H I J K j
  · exact C765 A B C D E F G H I J K j
  · exact C766 A B C D E F G H I J K j
  · exact C767 A B C D E F G H I J K j
  · exact C768 A B C D E F G H I J K j
  · exact C769 A B C D E F G H I J K j
  · exact C7610 A B C D E F G H I J K j

theorem WP760 : ∀ j : Fin 11, j < 0 → (P76.map F76) 0 j = 0 := by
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
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)

theorem WP761 : ∀ j : Fin 11, j < 1 → (P76.map F76) 1 j = 0 := by
  intro j hj
  fin_cases j
  · exact (congrArg F76 (show P76 1 0 = 0 from rfl)).trans (map_zero F76)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)

theorem WP762 : ∀ j : Fin 11, j < 2 → (P76.map F76) 2 j = 0 := by
  intro j hj
  fin_cases j
  · exact (congrArg F76 (show P76 2 0 = 0 from rfl)).trans (map_zero F76)
  · exact (congrArg F76 (show P76 2 1 = 0 from rfl)).trans (map_zero F76)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)

theorem WP763 : ∀ j : Fin 11, j < 3 → (P76.map F76) 3 j = 0 := by
  intro j hj
  fin_cases j
  · exact (congrArg F76 (show P76 3 0 = 0 from rfl)).trans (map_zero F76)
  · exact (congrArg F76 (show P76 3 1 = 0 from rfl)).trans (map_zero F76)
  · exact (congrArg F76 (show P76 3 2 = 0 from rfl)).trans (map_zero F76)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)

theorem WP764 : ∀ j : Fin 11, j < 4 → (P76.map F76) 4 j = 0 := by
  intro j hj
  fin_cases j
  · exact (congrArg F76 (show P76 4 0 = 0 from rfl)).trans (map_zero F76)
  · exact (congrArg F76 (show P76 4 1 = 0 from rfl)).trans (map_zero F76)
  · exact (congrArg F76 (show P76 4 2 = 0 from rfl)).trans (map_zero F76)
  · exact (congrArg F76 (show P76 4 3 = 0 from rfl)).trans (map_zero F76)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)

theorem WP765 : ∀ j : Fin 11, j < 5 → (P76.map F76) 5 j = 0 := by
  intro j hj
  fin_cases j
  · exact (congrArg F76 (show P76 5 0 = 0 from rfl)).trans (map_zero F76)
  · exact (congrArg F76 (show P76 5 1 = 0 from rfl)).trans (map_zero F76)
  · exact (congrArg F76 (show P76 5 2 = 0 from rfl)).trans (map_zero F76)
  · exact (congrArg F76 (show P76 5 3 = 0 from rfl)).trans (map_zero F76)
  · exact (congrArg F76 (show P76 5 4 = 0 from rfl)).trans (map_zero F76)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)

theorem WP766 : ∀ j : Fin 11, j < 6 → (P76.map F76) 6 j = 0 := by
  intro j hj
  fin_cases j
  · exact (congrArg F76 (show P76 6 0 = 0 from rfl)).trans (map_zero F76)
  · exact (congrArg F76 (show P76 6 1 = 0 from rfl)).trans (map_zero F76)
  · exact (congrArg F76 (show P76 6 2 = 0 from rfl)).trans (map_zero F76)
  · exact (congrArg F76 (show P76 6 3 = 0 from rfl)).trans (map_zero F76)
  · exact (congrArg F76 (show P76 6 4 = 0 from rfl)).trans (map_zero F76)
  · exact (congrArg F76 (show P76 6 5 = 0 from rfl)).trans (map_zero F76)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)

theorem WP767 : ∀ j : Fin 11, j < 7 → (P76.map F76) 7 j = 0 := by
  intro j hj
  fin_cases j
  · exact (congrArg F76 (show P76 7 0 = 0 from rfl)).trans (map_zero F76)
  · exact (congrArg F76 (show P76 7 1 = 0 from rfl)).trans (map_zero F76)
  · exact (congrArg F76 (show P76 7 2 = 0 from rfl)).trans (map_zero F76)
  · exact (congrArg F76 (show P76 7 3 = 0 from rfl)).trans (map_zero F76)
  · exact (congrArg F76 (show P76 7 4 = 0 from rfl)).trans (map_zero F76)
  · exact (congrArg F76 (show P76 7 5 = 0 from rfl)).trans (map_zero F76)
  · exact (congrArg F76 (show P76 7 6 = 0 from rfl)).trans (map_zero F76)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)

theorem WP768 : ∀ j : Fin 11, j < 8 → (P76.map F76) 8 j = 0 := by
  intro j hj
  fin_cases j
  · exact (congrArg F76 (show P76 8 0 = 0 from rfl)).trans (map_zero F76)
  · exact (congrArg F76 (show P76 8 1 = 0 from rfl)).trans (map_zero F76)
  · exact (congrArg F76 (show P76 8 2 = 0 from rfl)).trans (map_zero F76)
  · exact (congrArg F76 (show P76 8 3 = 0 from rfl)).trans (map_zero F76)
  · exact (congrArg F76 (show P76 8 4 = 0 from rfl)).trans (map_zero F76)
  · exact (congrArg F76 (show P76 8 5 = 0 from rfl)).trans (map_zero F76)
  · exact (congrArg F76 (show P76 8 6 = 0 from rfl)).trans (map_zero F76)
  · exact (congrArg F76 (show P76 8 7 = 0 from rfl)).trans (map_zero F76)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)

theorem WP769 : ∀ j : Fin 11, j < 9 → (P76.map F76) 9 j = 0 := by
  intro j hj
  fin_cases j
  · exact (congrArg F76 (show P76 9 0 = 0 from rfl)).trans (map_zero F76)
  · exact (congrArg F76 (show P76 9 1 = 0 from rfl)).trans (map_zero F76)
  · exact (congrArg F76 (show P76 9 2 = 0 from rfl)).trans (map_zero F76)
  · exact (congrArg F76 (show P76 9 3 = 0 from rfl)).trans (map_zero F76)
  · exact (congrArg F76 (show P76 9 4 = 0 from rfl)).trans (map_zero F76)
  · exact (congrArg F76 (show P76 9 5 = 0 from rfl)).trans (map_zero F76)
  · exact (congrArg F76 (show P76 9 6 = 0 from rfl)).trans (map_zero F76)
  · exact (congrArg F76 (show P76 9 7 = 0 from rfl)).trans (map_zero F76)
  · exact (congrArg F76 (show P76 9 8 = 0 from rfl)).trans (map_zero F76)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)

theorem WP7610 : ∀ j : Fin 11, j < 10 → (P76.map F76) 10 j = 0 := by
  intro j hj
  fin_cases j
  · exact (congrArg F76 (show P76 10 0 = 0 from rfl)).trans (map_zero F76)
  · exact (congrArg F76 (show P76 10 1 = 0 from rfl)).trans (map_zero F76)
  · exact (congrArg F76 (show P76 10 2 = 0 from rfl)).trans (map_zero F76)
  · exact (congrArg F76 (show P76 10 3 = 0 from rfl)).trans (map_zero F76)
  · exact (congrArg F76 (show P76 10 4 = 0 from rfl)).trans (map_zero F76)
  · exact (congrArg F76 (show P76 10 5 = 0 from rfl)).trans (map_zero F76)
  · exact (congrArg F76 (show P76 10 6 = 0 from rfl)).trans (map_zero F76)
  · exact (congrArg F76 (show P76 10 7 = 0 from rfl)).trans (map_zero F76)
  · exact (congrArg F76 (show P76 10 8 = 0 from rfl)).trans (map_zero F76)
  · exact (congrArg F76 (show P76 10 9 = 0 from rfl)).trans (map_zero F76)
  · exact absurd hj (by decide)

theorem Ptri76 : ∀ i j : Fin 11, j < i → (P76.map F76) i j = 0 := by
  intro i j hij
  fin_cases i
  · exact WP760 j hij
  · exact WP761 j hij
  · exact WP762 j hij
  · exact WP763 j hij
  · exact WP764 j hij
  · exact WP765 j hij
  · exact WP766 j hij
  · exact WP767 j hij
  · exact WP768 j hij
  · exact WP769 j hij
  · exact WP7610 j hij

theorem PD76 : ∀ i : Fin 11, (P76.map F76) i i = 1 := by
  intro i
  fin_cases i <;> simp [P76, Matrix.map_apply]

theorem Pdet76 : (P76.map F76).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (M := P76.map F76) Ptri76, R76, PD76 0, PD76 1, PD76 2, PD76 3, PD76 4, PD76 5, PD76 6, PD76 7, PD76 8, PD76 9, PD76 10]
  norm_num

theorem WT760 : ∀ A B C D E F G H I J K : ℤ, ∀ j : Fin 11, 0 < j → ((T76 A B C D E F G H I J K).map F76) 0 j = 0 := by
  intro A B C D E F G H I J K j hj
  fin_cases j
  · exact absurd hj (by decide)
  · exact (congrArg F76 (show T76 A B C D E F G H I J K 0 1 = 0 from rfl)).trans (map_zero F76)
  · exact (congrArg F76 (show T76 A B C D E F G H I J K 0 2 = 0 from rfl)).trans (map_zero F76)
  · exact (congrArg F76 (show T76 A B C D E F G H I J K 0 3 = 0 from rfl)).trans (map_zero F76)
  · exact (congrArg F76 (show T76 A B C D E F G H I J K 0 4 = 0 from rfl)).trans (map_zero F76)
  · exact (congrArg F76 (show T76 A B C D E F G H I J K 0 5 = 0 from rfl)).trans (map_zero F76)
  · exact (congrArg F76 (show T76 A B C D E F G H I J K 0 6 = 0 from rfl)).trans (map_zero F76)
  · exact (congrArg F76 (show T76 A B C D E F G H I J K 0 7 = 0 from rfl)).trans (map_zero F76)
  · exact (congrArg F76 (show T76 A B C D E F G H I J K 0 8 = 0 from rfl)).trans (map_zero F76)
  · exact (congrArg F76 (show T76 A B C D E F G H I J K 0 9 = 0 from rfl)).trans (map_zero F76)
  · exact (congrArg F76 (show T76 A B C D E F G H I J K 0 10 = 0 from rfl)).trans (map_zero F76)

theorem WT761 : ∀ A B C D E F G H I J K : ℤ, ∀ j : Fin 11, 1 < j → ((T76 A B C D E F G H I J K).map F76) 1 j = 0 := by
  intro A B C D E F G H I J K j hj
  fin_cases j
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact (congrArg F76 (show T76 A B C D E F G H I J K 1 2 = 0 from rfl)).trans (map_zero F76)
  · exact (congrArg F76 (show T76 A B C D E F G H I J K 1 3 = 0 from rfl)).trans (map_zero F76)
  · exact (congrArg F76 (show T76 A B C D E F G H I J K 1 4 = 0 from rfl)).trans (map_zero F76)
  · exact (congrArg F76 (show T76 A B C D E F G H I J K 1 5 = 0 from rfl)).trans (map_zero F76)
  · exact (congrArg F76 (show T76 A B C D E F G H I J K 1 6 = 0 from rfl)).trans (map_zero F76)
  · exact (congrArg F76 (show T76 A B C D E F G H I J K 1 7 = 0 from rfl)).trans (map_zero F76)
  · exact (congrArg F76 (show T76 A B C D E F G H I J K 1 8 = 0 from rfl)).trans (map_zero F76)
  · exact (congrArg F76 (show T76 A B C D E F G H I J K 1 9 = 0 from rfl)).trans (map_zero F76)
  · exact (congrArg F76 (show T76 A B C D E F G H I J K 1 10 = 0 from rfl)).trans (map_zero F76)

theorem WT762 : ∀ A B C D E F G H I J K : ℤ, ∀ j : Fin 11, 2 < j → ((T76 A B C D E F G H I J K).map F76) 2 j = 0 := by
  intro A B C D E F G H I J K j hj
  fin_cases j
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact (congrArg F76 (show T76 A B C D E F G H I J K 2 3 = 0 from rfl)).trans (map_zero F76)
  · exact (congrArg F76 (show T76 A B C D E F G H I J K 2 4 = 0 from rfl)).trans (map_zero F76)
  · exact (congrArg F76 (show T76 A B C D E F G H I J K 2 5 = 0 from rfl)).trans (map_zero F76)
  · exact (congrArg F76 (show T76 A B C D E F G H I J K 2 6 = 0 from rfl)).trans (map_zero F76)
  · exact (congrArg F76 (show T76 A B C D E F G H I J K 2 7 = 0 from rfl)).trans (map_zero F76)
  · exact (congrArg F76 (show T76 A B C D E F G H I J K 2 8 = 0 from rfl)).trans (map_zero F76)
  · exact (congrArg F76 (show T76 A B C D E F G H I J K 2 9 = 0 from rfl)).trans (map_zero F76)
  · exact (congrArg F76 (show T76 A B C D E F G H I J K 2 10 = 0 from rfl)).trans (map_zero F76)

theorem WT763 : ∀ A B C D E F G H I J K : ℤ, ∀ j : Fin 11, 3 < j → ((T76 A B C D E F G H I J K).map F76) 3 j = 0 := by
  intro A B C D E F G H I J K j hj
  fin_cases j
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact (congrArg F76 (show T76 A B C D E F G H I J K 3 4 = 0 from rfl)).trans (map_zero F76)
  · exact (congrArg F76 (show T76 A B C D E F G H I J K 3 5 = 0 from rfl)).trans (map_zero F76)
  · exact (congrArg F76 (show T76 A B C D E F G H I J K 3 6 = 0 from rfl)).trans (map_zero F76)
  · exact (congrArg F76 (show T76 A B C D E F G H I J K 3 7 = 0 from rfl)).trans (map_zero F76)
  · exact (congrArg F76 (show T76 A B C D E F G H I J K 3 8 = 0 from rfl)).trans (map_zero F76)
  · exact (congrArg F76 (show T76 A B C D E F G H I J K 3 9 = 0 from rfl)).trans (map_zero F76)
  · exact (congrArg F76 (show T76 A B C D E F G H I J K 3 10 = 0 from rfl)).trans (map_zero F76)

theorem WT764 : ∀ A B C D E F G H I J K : ℤ, ∀ j : Fin 11, 4 < j → ((T76 A B C D E F G H I J K).map F76) 4 j = 0 := by
  intro A B C D E F G H I J K j hj
  fin_cases j
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact (congrArg F76 (show T76 A B C D E F G H I J K 4 5 = 0 from rfl)).trans (map_zero F76)
  · exact (congrArg F76 (show T76 A B C D E F G H I J K 4 6 = 0 from rfl)).trans (map_zero F76)
  · exact (congrArg F76 (show T76 A B C D E F G H I J K 4 7 = 0 from rfl)).trans (map_zero F76)
  · exact (congrArg F76 (show T76 A B C D E F G H I J K 4 8 = 0 from rfl)).trans (map_zero F76)
  · exact (congrArg F76 (show T76 A B C D E F G H I J K 4 9 = 0 from rfl)).trans (map_zero F76)
  · exact (congrArg F76 (show T76 A B C D E F G H I J K 4 10 = 0 from rfl)).trans (map_zero F76)

theorem WT765 : ∀ A B C D E F G H I J K : ℤ, ∀ j : Fin 11, 5 < j → ((T76 A B C D E F G H I J K).map F76) 5 j = 0 := by
  intro A B C D E F G H I J K j hj
  fin_cases j
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact (congrArg F76 (show T76 A B C D E F G H I J K 5 6 = 0 from rfl)).trans (map_zero F76)
  · exact (congrArg F76 (show T76 A B C D E F G H I J K 5 7 = 0 from rfl)).trans (map_zero F76)
  · exact (congrArg F76 (show T76 A B C D E F G H I J K 5 8 = 0 from rfl)).trans (map_zero F76)
  · exact (congrArg F76 (show T76 A B C D E F G H I J K 5 9 = 0 from rfl)).trans (map_zero F76)
  · exact (congrArg F76 (show T76 A B C D E F G H I J K 5 10 = 0 from rfl)).trans (map_zero F76)

theorem WT766 : ∀ A B C D E F G H I J K : ℤ, ∀ j : Fin 11, 6 < j → ((T76 A B C D E F G H I J K).map F76) 6 j = 0 := by
  intro A B C D E F G H I J K j hj
  fin_cases j
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact (congrArg F76 (show T76 A B C D E F G H I J K 6 7 = 0 from rfl)).trans (map_zero F76)
  · exact (congrArg F76 (show T76 A B C D E F G H I J K 6 8 = 0 from rfl)).trans (map_zero F76)
  · exact (congrArg F76 (show T76 A B C D E F G H I J K 6 9 = 0 from rfl)).trans (map_zero F76)
  · exact (congrArg F76 (show T76 A B C D E F G H I J K 6 10 = 0 from rfl)).trans (map_zero F76)

theorem WT767 : ∀ A B C D E F G H I J K : ℤ, ∀ j : Fin 11, 7 < j → ((T76 A B C D E F G H I J K).map F76) 7 j = 0 := by
  intro A B C D E F G H I J K j hj
  fin_cases j
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact (congrArg F76 (show T76 A B C D E F G H I J K 7 8 = 0 from rfl)).trans (map_zero F76)
  · exact (congrArg F76 (show T76 A B C D E F G H I J K 7 9 = 0 from rfl)).trans (map_zero F76)
  · exact (congrArg F76 (show T76 A B C D E F G H I J K 7 10 = 0 from rfl)).trans (map_zero F76)

theorem WT768 : ∀ A B C D E F G H I J K : ℤ, ∀ j : Fin 11, 8 < j → ((T76 A B C D E F G H I J K).map F76) 8 j = 0 := by
  intro A B C D E F G H I J K j hj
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
  · exact (congrArg F76 (show T76 A B C D E F G H I J K 8 9 = 0 from rfl)).trans (map_zero F76)
  · exact (congrArg F76 (show T76 A B C D E F G H I J K 8 10 = 0 from rfl)).trans (map_zero F76)

theorem WT769 : ∀ A B C D E F G H I J K : ℤ, ∀ j : Fin 11, 9 < j → ((T76 A B C D E F G H I J K).map F76) 9 j = 0 := by
  intro A B C D E F G H I J K j hj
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
  · exact absurd hj (by decide)
  · exact (congrArg F76 (show T76 A B C D E F G H I J K 9 10 = 0 from rfl)).trans (map_zero F76)

theorem WT7610 : ∀ A B C D E F G H I J K : ℤ, ∀ j : Fin 11, 10 < j → ((T76 A B C D E F G H I J K).map F76) 10 j = 0 := by
  intro A B C D E F G H I J K j hj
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
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)

theorem Ttri76 : ∀ A B C D E F G H I J K : ℤ, ∀ i j : Fin 11, i < j → ((T76 A B C D E F G H I J K).map F76) i j = 0 := by
  intro A B C D E F G H I J K i j hij
  fin_cases i
  · exact WT760 A B C D E F G H I J K j hij
  · exact WT761 A B C D E F G H I J K j hij
  · exact WT762 A B C D E F G H I J K j hij
  · exact WT763 A B C D E F G H I J K j hij
  · exact WT764 A B C D E F G H I J K j hij
  · exact WT765 A B C D E F G H I J K j hij
  · exact WT766 A B C D E F G H I J K j hij
  · exact WT767 A B C D E F G H I J K j hij
  · exact WT768 A B C D E F G H I J K j hij
  · exact WT769 A B C D E F G H I J K j hij
  · exact WT7610 A B C D E F G H I J K j hij

theorem TD76 : ∀ A B C D E F G H I J K : ℤ, ∀ i : Fin 11, ((T76 A B C D E F G H I J K).map F76) i i = F76 (A + 2 * B + 4 * C + 8 * D + 16 * E + 32 * F + 64 * G + 128 * H + 256 * I + 512 * J + 1024 * K) := by
  intro A B C D E F G H I J K i
  fin_cases i <;> simp [T76, Matrix.map_apply]

theorem Tdet76 : ∀ A B C D E F G H I J K : ℤ, ((T76 A B C D E F G H I J K).map F76).det = (F76 (A + 2 * B + 4 * C + 8 * D + 16 * E + 32 * F + 64 * G + 128 * H + 256 * I + 512 * J + 1024 * K)) ^ 11 := by
  intro A B C D E F G H I J K
  rw [Matrix.det_of_isLowerTriangular _ (Ttri76 A B C D E F G H I J K), R76, TD76 A B C D E F G H I J K 0, TD76 A B C D E F G H I J K 1, TD76 A B C D E F G H I J K 2, TD76 A B C D E F G H I J K 3, TD76 A B C D E F G H I J K 4, TD76 A B C D E F G H I J K 5, TD76 A B C D E F G H I J K 6, TD76 A B C D E F G H I J K 7, TD76 A B C D E F G H I J K 8, TD76 A B C D E F G H I J K 9, TD76 A B C D E F G H I J K 10]
  ring

theorem Det76 : ∀ A B C D E F G H I J K : ℤ, ((Matrix.det (M76 A B C D E F G H I J K) : ℤ) : ZMod 23) = (F76 (A + 2 * B + 4 * C + 8 * D + 16 * E + 32 * F + 64 * G + 128 * H + 256 * I + 512 * J + 1024 * K)) ^ 11 := by
  intro A B C D E F G H I J K
  have hdet := congrArg Matrix.det (Conj76 A B C D E F G H I J K)
  rw [Matrix.det_mul, Matrix.det_mul, Pdet76, Tdet76 A B C D E F G H I J K] at hdet
  have hcast : ((Matrix.det (M76 A B C D E F G H I J K) : ℤ) : ZMod 23) = ((M76 A B C D E F G H I J K).map F76).det :=
    Int.cast_det _
  rw [hcast]
  simpa using hdet

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiTwentyThreeTraceNormSieve : ∀ A B C D E F G H I J K S N : ℤ, (S = 1 ∨ S = (-1)) → N = Matrix.det (Matrix.of ![![A, K, J - K, I - J + 11 * K, H - I + 11 * J - 12 * K, G - H + 11 * I - 12 * J + 77 * K, F - G + 11 * H - 12 * I + 77 * J - 90 * K, E - F + 11 * G - 12 * H + 77 * I - 90 * J + 440 * K, D - E + 11 * F - 12 * G + 77 * H - 90 * I + 440 * J - 544 * K, C - D + 11 * E - 12 * F + 77 * G - 90 * H + 440 * I - 544 * J + 2244 * K, B - C + 11 * D - 12 * E + 77 * F - 90 * G + 440 * H - 544 * I + 2244 * J - 2907 * K], ![B, A + 6 * K, 6 * J - 5 * K, 6 * I - 5 * J + 65 * K, 6 * H - 5 * I + 65 * J - 61 * K, 6 * G - 5 * H + 65 * I - 61 * J + 450 * K, 6 * F - 5 * G + 65 * H - 61 * I + 450 * J - 463 * K, 6 * E - 5 * F + 65 * G - 61 * H + 450 * I - 463 * J + 2550 * K, 6 * D - 5 * E + 65 * F - 61 * G + 450 * H - 463 * I + 2550 * J - 2824 * K, 6 * C - 5 * D + 65 * E - 61 * F + 450 * G - 463 * H + 2550 * I - 2824 * J + 12920 * K, 6 * B - 5 * C + 65 * D - 61 * E + 450 * F - 463 * G + 2550 * H - 2824 * I + 12920 * J - 15198 * K], ![C, B - 15 * K, A - 15 * J + 21 * K, -15 * I + 21 * J - 170 * K, -15 * H + 21 * I - 170 * J + 245 * K, -15 * G + 21 * H - 170 * I + 245 * J - 1216 * K, -15 * F + 21 * G - 170 * H + 245 * I - 1216 * J + 1800 * K, -15 * E + 21 * F - 170 * G + 245 * H - 1216 * I + 1800 * J - 7063 * K, -15 * D + 21 * E - 170 * F + 245 * G - 1216 * H + 1800 * I - 7063 * J + 10710 * K, -15 * C + 21 * D - 170 * E + 245 * F - 1216 * G + 1800 * H - 7063 * I + 10710 * J - 36484 * K, -15 * B + 21 * C - 170 * D + 245 * E - 1216 * F + 1800 * G - 7063 * H + 10710 * I - 36484 * J + 56525 * K], ![D, C - 35 * K, B - 35 * J + 20 * K, A - 35 * I + 20 * J - 364 * K, -35 * H + 20 * I - 364 * J + 250 * K, -35 * G + 20 * H - 364 * I + 250 * J - 2450 * K, -35 * F + 20 * G - 364 * H + 250 * I - 2450 * J + 1934 * K, -35 * E + 20 * F - 364 * G + 250 * H - 2450 * I + 1934 * J - 13600 * K, -35 * D + 20 * E - 364 * F + 250 * G - 2450 * H + 1934 * I - 13600 * J + 11977 * K, -35 * C + 20 * D - 364 * E + 250 * F - 2450 * G + 1934 * H - 13600 * I + 11977 * J - 67830 * K, -35 * B + 20 * C - 364 * D + 250 * E - 2450 * F + 1934 * G - 13600 * H + 11977 * I - 67830 * J + 65261 * K], ![E, D + 35 * K, C + 35 * J - 70 * K, B + 35 * I - 70 * J + 405 * K, A + 35 * H - 70 * I + 405 * J - 784 * K, 35 * G - 70 * H + 405 * I - 784 * J + 2945 * K, 35 * F - 70 * G + 405 * H - 784 * I + 2945 * J - 5600 * K, 35 * E - 70 * F + 405 * G - 784 * H + 2945 * I - 5600 * J + 17334 * K, 35 * D - 70 * E + 405 * F - 784 * G + 2945 * H - 5600 * I + 17334 * J - 32640 * K, 35 * C - 70 * D + 405 * E - 784 * F + 2945 * G - 5600 * H + 17334 * I - 32640 * J + 90517 * K, 35 * B - 70 * C + 405 * D - 784 * E + 2945 * F - 5600 * G + 17334 * H - 32640 * I + 90517 * J - 169575 * K], ![F, E + 56 * K, D + 56 * J - 21 * K, C + 56 * I - 21 * J + 546 * K, B + 56 * H - 21 * I + 546 * J - 267 * K, A + 56 * G - 21 * H + 546 * I - 267 * J + 3528 * K, 56 * F - 21 * G + 546 * H - 267 * I + 3528 * J - 2095 * K, 56 * E - 21 * F + 546 * G - 267 * H + 3528 * I - 2095 * J + 19040 * K, 56 * D - 21 * E + 546 * F - 267 * G + 3528 * H - 2095 * I + 19040 * J - 13130 * K, 56 * C - 21 * D + 546 * E - 267 * F + 3528 * G - 2095 * H + 19040 * I - 13130 * J + 93024 * K, 56 * B - 21 * C + 546 * D - 267 * E + 3528 * F - 2095 * G + 19040 * H - 13130 * I + 93024 * J - 72275 * K], ![G, F - 28 * K, E - 28 * J + 84 * K, D - 28 * I + 84 * J - 329 * K, C - 28 * H + 84 * I - 329 * J + 882 * K, B - 28 * G + 84 * H - 329 * I + 882 * J - 2423 * K, A - 28 * F + 84 * G - 329 * H + 882 * I - 2423 * J + 6048 * K, -28 * E + 84 * F - 329 * G + 882 * H - 2423 * I + 6048 * J - 14415 * K, -28 * D + 84 * E - 329 * F + 882 * G - 2423 * H + 6048 * I - 14415 * J + 34272 * K, -28 * C + 84 * D - 329 * E + 882 * F - 2423 * G + 6048 * H - 14415 * I + 34272 * J - 75962 * K, -28 * B + 84 * C - 329 * D + 882 * E - 2423 * F + 6048 * G - 14415 * H + 34272 * I - 75962 * J + 174420 * K], ![H, G - 36 * K, F - 36 * J + 8 * K, E - 36 * I + 8 * J - 312 * K, D - 36 * H + 8 * I - 312 * J + 103 * K, C - 36 * G + 8 * H - 312 * I + 103 * J - 1890 * K, B - 36 * F + 8 * G - 312 * H + 103 * I - 1890 * J + 817 * K, A - 36 * E + 8 * F - 312 * G + 103 * H - 1890 * I + 817 * J - 9792 * K, -36 * D + 8 * E - 312 * F + 103 * G - 1890 * H + 817 * I - 9792 * J + 5169 * K, -36 * C + 8 * D - 312 * E + 103 * F - 1890 * G + 817 * H - 9792 * I + 5169 * J - 46512 * K, -36 * B + 8 * C - 312 * D + 103 * E - 1890 * F + 817 * G - 9792 * H + 5169 * I - 46512 * J + 28690 * K], ![I, H + 9 * K, G + 9 * J - 45 * K, F + 9 * I - 45 * J + 107 * K, E + 9 * H - 45 * I + 107 * J - 420 * K, D + 9 * G - 45 * H + 107 * I - 420 * J + 796 * K, C + 9 * F - 45 * G + 107 * H - 420 * I + 796 * J - 2700 * K, B + 9 * E - 45 * F + 107 * G - 420 * H + 796 * I - 2700 * J + 4777 * K, A + 9 * D - 45 * E + 107 * F - 420 * G + 796 * H - 2700 * I + 4777 * J - 14688 * K, 9 * C - 45 * D + 107 * E - 420 * F + 796 * G - 2700 * H + 4777 * I - 14688 * J + 25365 * K, 9 * B - 45 * C + 107 * D - 420 * E + 796 * F - 2700 * G + 4777 * H - 14688 * I + 25365 * J - 72675 * K], ![J, I + 10 * K, H + 10 * J - K, G + 10 * I - J + 65 * K, F + 10 * H - I + 65 * J - 13 * K, E + 10 * G - H + 65 * I - 13 * J + 350 * K, D + 10 * F - G + 65 * H - 13 * I + 350 * J - 104 * K, C + 10 * E - F + 65 * G - 13 * H + 350 * I - 104 * J + 1700 * K, B + 10 * D - E + 65 * F - 13 * G + 350 * H - 104 * I + 1700 * J - 663 * K, A + 10 * C - D + 65 * E - 13 * F + 350 * G - 104 * H + 1700 * I - 663 * J + 7752 * K, 10 * B - C + 65 * D - 13 * E + 350 * F - 104 * G + 1700 * H - 663 * I + 7752 * J - 3705 * K], ![K, J - K, I - J + 11 * K, H - I + 11 * J - 12 * K, G - H + 11 * I - 12 * J + 77 * K, F - G + 11 * H - 12 * I + 77 * J - 90 * K, E - F + 11 * G - 12 * H + 77 * I - 90 * J + 440 * K, D - E + 11 * F - 12 * G + 77 * H - 90 * I + 440 * J - 544 * K, C - D + 11 * E - 12 * F + 77 * G - 90 * H + 440 * I - 544 * J + 2244 * K, B - C + 11 * D - 12 * E + 77 * F - 90 * G + 440 * H - 544 * I + 2244 * J - 2907 * K, A - B + 11 * C - 12 * D + 77 * E - 90 * F + 440 * G - 544 * H + 2244 * I - 2907 * J + 10659 * K]]) → (N = 1 ∨ N = (-1) ∨ N = 2 ∨ N = (-2) ∨ N = 5 ∨ N = (-5)) → (∃ L : ℤ, A + 2 * B + 4 * C + 8 * D + 16 * E + 32 * F + 64 * G + 128 * H + 256 * I + 512 * J + 1024 * K = S + 23 * L) → N = S := by
  intro A B C D E F G H I J K S N hS hN hvals hcong
  obtain ⟨L, hL⟩ := hcong
  have hmod : ((N : ℤ) : ZMod 23) = ((S : ℤ) : ZMod 23) := by
    rw [hN]
    change ((Matrix.det (M76 A B C D E F G H I J K) : ℤ) : ZMod 23) = ((S : ℤ) : ZMod 23)
    rw [Det76 A B C D E F G H I J K]
    have hu : F76 (A + 2 * B + 4 * C + 8 * D + 16 * E + 32 * F + 64 * G + 128 * H + 256 * I + 512 * J + 1024 * K) = ((S : ℤ) : ZMod 23) := by
      rw [hL, map_add, map_mul, show F76 23 = 0 by decide, zero_mul, add_zero]
      first | rfl | simp [F76]
    rw [hu]
    rcases hS with rfl | rfl <;> decide
  have hdvd : (23 : ℤ) ∣ N - S := by
    have hmeq := (ZMod.intCast_eq_intCast_iff N S 23).mp (by simpa using hmod)
    have hd := (Int.modEq_iff_dvd).mp hmeq
    exact dvd_neg.mp (by simpa using hd)
  obtain ⟨Q, hQ⟩ := hdvd
  rcases hS with hS | hS <;> rcases hvals with h | h | h | h | h | h <;> omega
