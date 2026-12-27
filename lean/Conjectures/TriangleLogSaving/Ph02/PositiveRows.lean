import Conjectures.TriangleLogSaving.Ph02.PositiveBase

namespace PH2.Plus
open F Finset PBGuard

def group0 (i : ℕ) : List ℕ :=
  if i = 0 then [10,13,15,23,25,33,34,36,37,44,45,47,48,51,53,55,57,60,66,69,71,78,83,84,100,108,114,130,165] else
  if i = 1 then [0,4,6,8,11,14,16,17,30,35,50,63,73,81,95,103,110,126,133,135,141] else
  if i = 2 then [1,3,9,12,21,32,38,39,41,42,43,46,52,54,56,61,68,75,77,79,82,93,96,106,115,123,127,138] else
  if i = 3 then [2,5,7,18,19,20,22,24,26,27,29,31,40,49,58,59,62,65,70,85,86,91,120,145,146] else
  if i = 4 then [105,111,119,128,134,152,159,160,161,167] else
  if i = 5 then [28,80,92,113,134,139,152,160,166,169] else
  if i = 6 then [74,76,97,99,109,118,125,129,142,148,150,153,157,162,164,170] else
  if i = 7 then [67,89,94,98,101,102,107,131,132,137,143,144,147,154,156,163] else
  if i = 8 then [64,72,87,88,90,104,112,116,117,121,122,124,136,140,149,151,155,158,168] else
  if i = 9 then [5,7,10,16,30,38,42,48,55,56,58,59,60,61,65,72,77,87,88,89,94,101,103,105,112,114,116,119,129] else
  if i = 10 then [1,2,3,11,14,18,25,29,34,35,40,44,52,53,64,69,70,90,104,111,117,128,143,162] else
  if i = 11 then [0,4,9,12,15,19,21,22,23,45,49,50,51,57,67,74,82,96,98,102,107,118,124,125,126,169] else
  if i = 12 then [6,8,13,17,20,24,27,28,32,37,39,43,46,47,54,76,80,81,92,97,99,109,113,136,137] else
  if i = 13 then [85,110,120,133,138,151,163,164,165,167] else
  if i = 14 then [31,73,86,138,159,163,168,170] else
  if i = 15 then [41,63,75,79,95,123,130,140,142,146,147,150,157,161] else
  []

def group16 (i : ℕ) : List ℕ :=
  if i = 16 then [33,36,66,68,78,93,106,115,131,132,141,144,145,149,153,156,166] else
  if i = 17 then [26,62,71,83,84,91,100,108,121,122,127,135,139,148,154,155,158] else
  if i = 18 then [3,10,19,21,22,33,34,35,36,63,67,75,76,78,85,89,94,97,99,101,109,110,120,123,125,133,158,160] else
  if i = 19 then [1,5,11,14,15,18,20,23,28,30,41,43,44,46,57,58,74,79,95,105,113,118,121,131,164] else
  if i = 20 then [6,16,26,29,37,47,50,52,62,64,66,68,70,72,87,88,91,93,98,100,102,106,107,108,112,115,150,152,168] else
  if i = 21 then [0,4,7,9,12,13,24,27,31,42,71,73,80,83,84,86,90,92,104,111,114,116,117,119,126,128,132,142] else
  if i = 22 then [2,25,40,48,53,55,59,65,69,124,127,134,135,136,140,148,149,154,165] else
  if i = 23 then [32,49,103,139,144,151,157,167] else
  if i = 24 then [8,17,39,54,81,82,96,122,129,130,146,156,161,162,169,170] else
  if i = 25 then [38,45,51,56,60,61,77,137,141,143,145,147,153,155,159,166] else
  if i = 26 then [133,167] else
  if i = 27 then [103,167] else
  if i = 28 then [123,161] else
  if i = 29 then [96,161] else
  if i = 30 then [81,169] else
  if i = 31 then [115,166] else
  []

def group32 (i : ℕ) : List ℕ :=
  if i = 32 then [77,166] else
  if i = 33 then [106,153] else
  if i = 34 then [61,153] else
  if i = 35 then [100,148] else
  if i = 36 then [110,163] else
  if i = 37 then [73,163] else
  if i = 38 then [108,154] else
  if i = 39 then [69,154] else
  if i = 40 then [120,151] else
  if i = 41 then [49,151] else
  if i = 42 then [114,165] else
  if i = 43 then [65,165] else
  if i = 44 then [99,164] else
  if i = 45 then [118,170] else
  if i = 46 then [82,170] else
  if i = 47 then [117,168] else
  []

def group48 (i : ℕ) : List ℕ :=
  if i = 48 then [70,168] else
  if i = 49 then [98,147] else
  if i = 50 then [51,147] else
  if i = 51 then [90,140] else
  if i = 52 then [40,140] else
  if i = 53 then [116,149] else
  if i = 54 then [48,149] else
  if i = 55 then [113,139] else
  if i = 56 then [32,139] else
  if i = 57 then [105,134] else
  if i = 58 then [28,134] else
  if i = 59 then [125,157] else
  if i = 60 then [75,157] else
  if i = 61 then [102,144] else
  if i = 62 then [68,144] else
  if i = 63 then [107,156] else
  []

def group64 (i : ℕ) : List ℕ :=
  if i = 64 then [66,156] else
  if i = 65 then [87,122] else
  if i = 66 then [62,122] else
  if i = 67 then [128,159] else
  if i = 68 then [86,159] else
  if i = 69 then [104,155] else
  if i = 70 then [71,155] else
  if i = 71 then [95,130] else
  if i = 72 then [17,130] else
  if i = 73 then [93,141] else
  if i = 74 then [56,141] else
  if i = 75 then [83,135] else
  if i = 76 then [53,135] else
  if i = 77 then [85,138] else
  if i = 78 then [31,138] else
  if i = 79 then [84,127] else
  []

def group80 (i : ℕ) : List ℕ :=
  if i = 80 then [25,127] else
  if i = 81 then [79,146] else
  if i = 82 then [54,146] else
  if i = 83 then [78,145] else
  if i = 84 then [45,145] else
  if i = 85 then [76,129] else
  if i = 86 then [8,129] else
  if i = 87 then [97,162] else
  if i = 88 then [39,162] else
  if i = 89 then [94,143] else
  if i = 90 then [38,143] else
  if i = 91 then [64,124] else
  if i = 92 then [2,124] else
  if i = 93 then [101,137] else
  if i = 94 then [60,137] else
  if i = 95 then [88,136] else
  []

def group96 (i : ℕ) : List ℕ :=
  if i = 96 then [59,136] else
  if i = 97 then [119,160] else
  if i = 98 then [92,160] else
  if i = 99 then [112,158] else
  if i = 100 then [89,131] else
  if i = 101 then [36,131] else
  if i = 102 then [72,121] else
  if i = 103 then [26,121] else
  if i = 104 then [111,152] else
  if i = 105 then [80,152] else
  if i = 106 then [109,150] else
  if i = 107 then [63,150] else
  if i = 108 then [74,142] else
  if i = 109 then [41,142] else
  if i = 110 then [67,132] else
  if i = 111 then [33,132] else
  []

def group112 (i : ℕ) : List ℕ :=
  if i = 112 then [23,34,47,48,71] else
  if i = 113 then [36,37,45,53,84] else
  if i = 114 then [15,33,60,69,100] else
  if i = 115 then [13,44,51,55,78,108] else
  if i = 116 then [10,25,57,66,83] else
  if i = 117 then [8,11,50,73,133] else
  if i = 118 then [4,16,35,81,95] else
  if i = 119 then [6,14,103,110,126] else
  if i = 120 then [9,39,56,79,106] else
  if i = 121 then [21,38,41,54,68] else
  if i = 122 then [12,46,52,75,77] else
  if i = 123 then [1,32,42,82,93,123] else
  if i = 124 then [3,43,61,96,115] else
  if i = 125 then [27,49,58,70,85] else
  if i = 126 then [2,5,24,91] else
  if i = 127 then [18,59,62,86,120] else
  []

def group128 (i : ℕ) : List ℕ :=
  if i = 128 then [19,20,29,31,65] else
  if i = 129 then [7,22,26,40] else
  if i = 130 then [7,10,56,87,105] else
  if i = 131 then [5,38,48,112,119] else
  if i = 132 then [59,61,72,89,103,114] else
  if i = 133 then [16,55,58,77,101,116] else
  if i = 134 then [30,42,60,65,88,94] else
  if i = 135 then [1,29,53,90] else
  if i = 136 then [14,25,70,104] else
  if i = 137 then [3,40,44,64,128] else
  if i = 138 then [2,11,34,111] else
  if i = 139 then [18,35,52,69,117] else
  if i = 140 then [45,50,67,74,96] else
  if i = 141 then [12,19,51,107,118] else
  if i = 142 then [0,15,21,49,98] else
  if i = 143 then [9,22,23,102] else
  []

def group144 (i : ℕ) : List ℕ :=
  if i = 144 then [4,57,82,125] else
  if i = 145 then [8,46,47,92] else
  if i = 146 then [6,13,28,54,76] else
  if i = 147 then [17,20,32,80,99] else
  if i = 148 then [27,37,43,81,97] else
  if i = 149 then [24,39,109,113] else
  if i = 150 then [34,63,67,76,85] else
  if i = 151 then [10,19,97,110,123] else
  if i = 152 then [21,35,78,89,99] else
  if i = 153 then [3,33,101,120,125] else
  if i = 154 then [22,36,75,94,109,133] else
  if i = 155 then [1,5,28,74,95] else
  if i = 156 then [44,79,118] else
  if i = 157 then [18,23,30,43] else
  if i = 158 then [14,15,20,105] else
  if i = 159 then [11,41,57,58,113] else
  []

def group160 (i : ℕ) : List ℕ :=
  if i = 160 then [29,50,68,87,108] else
  if i = 161 then [16,47,62,64,106] else
  if i = 162 then [6,26,52,66,98,112] else
  if i = 163 then [37,72,91,93,107] else
  if i = 164 then [88,100,102,115] else
  if i = 165 then [0,31,84,92,111,116] else
  if i = 166 then [24,42,71,117,126] else
  if i = 167 then [9,27,73,114,128] else
  if i = 168 then [4,7,13,104] else
  if i = 169 then [12,142] else
  if i = 170 then [80,86,90] else
  if i = 171 then [83,119,132] else
  if i = 172 then [0,17,30,63,135,141] else
  if i = 173 then [124,126,169] else
  if i = 174 then [46,121,131,164] else
  if i = 175 then [55,134,148] else
  []

def group176 (i : ℕ) : List ℕ :=
  if i = 176 then [83,91,135,139,158] else
  if i = 177 then [0,4,6,8,11,14,16,17,30,35,50,63,64,72,73,74,76,81,87,88,90,95,97,99,103,104,109,110,112,116,117,118,121,122,124,125,126,129,133,135,136,140,141,142,148,149,150,151,153,155,157,158,162,164,168,170] else
  if i = 178 then [164,165] else
  if i = 179 then [21,34,35,63,67,76,78,85,89,99,158,160] else
  if i = 180 then [29,50] else
  if i = 181 then [37,53] else
  []

def firstRows (i : ℕ) : List ℕ :=
  if i < 16 then group0 i else
  if i < 32 then group16 i else
  if i < 48 then group32 i else
  if i < 64 then group48 i else
  if i < 80 then group64 i else
  if i < 96 then group80 i else
  if i < 112 then group96 i else
  if i < 128 then group112 i else
  if i < 144 then group128 i else
  if i < 160 then group144 i else
  if i < 176 then group160 i else
  if i < 192 then group176 i else
  []

def rowsX (i : ℕ) : List ℕ :=
  if i < 182 then firstRows i else
  if i = 182 then [30,63] else [0,17,135,141]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 50000000 in
theorem sparseX : Sparse tX rowsX := by decide +kernel

def rowsY (i : ℕ) : List ℕ :=
  if i < 182 then firstRows i else
  if i = 182 then [46,131] else [121,164]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 50000000 in
theorem sparseY : Sparse tY rowsY := by decide +kernel


end PH2.Plus
