import Conjectures.ArxivProblems.FourHomogeneous.Part50
import Conjectures.ArxivProblems.FourHomogeneous.Part53

/-! Cubic graph colourings. Original proofs by the Codex team. -/

/- OctProject -/
section
namespace Chroma.Oct.Fiber

/-- The three blocks of a coordinate, starting at its zero block. -/
private def spread (w A : ℕ) : ℕ :=
  A ||| (A <<< w) ||| (A <<< (2*w))

/-- Mask of words whose digit at position i is zero, for i < n. -/
def zerosAt (i : ℕ) : ℕ → ℕ
  | 0 => (1 <<< (3^i)) - 1
  | k+1 => if k ≤ i then (1 <<< (3^i)) - 1 else spread (3^k) (zerosAt i k)

/-- Keep digit i visible while projecting away the other varying digits.
Each eliminated digit leaves all its information at its zero block. -/
private def reduceExcept (n T h i : ℕ) : ℕ → ℕ
  | 0 => T
  | k+1 =>
    let A := reduceExcept n T h i k
    if k = i then A else if val h k = 0 then A else
    let w := 3^k
    zerosAt k n &&& (A ||| (A >>> w) ||| (A >>> (2*w)))

/-- At digit i require all three colours or at least two distinct colours. -/
private def enough (w m A : ℕ) : ℕ :=
  let B := A >>> w
  let C := A >>> (2*w)
  if m = 1 then A &&& B &&& C else (A &&& B) ||| ((A ||| B) &&& C)

private def checkDigits (n T h : ℕ) : ℕ → ℕ
  | 0 => (1 <<< (3^n)) - 1
  | i+1 =>
    let S := checkDigits n T h i
    let m := val h i
    if m = 0 then S else
    S &&& zerosAt i n &&& enough (3^i) m (reduceExcept n T h i n)

private def restore (S h : ℕ) : ℕ → ℕ
  | 0 => S
  | k+1 =>
    let A := restore S h k
    if val h k = 0 then A else spread (3^k) A

/-- Retain the words in T whose fibre passes all coordinate tests. -/
def projection (n T h : ℕ) : ℕ :=
  T &&& restore (checkDigits n T h n) h n

/- Addresses of ternary words, including partially projected words. -/
def addr (u : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => u k * 3^k + addr u k

private theorem val_bound (x i : ℕ) : val x i < 3 :=
  Nat.mod_lt _ (by decide)

theorem addr_val (x n : ℕ) : addr (val x) n = x % (3^n) := by
  induction n with
  | zero => simp [addr,Nat.mod_one]
  | succ k ih =>
    rw [addr,ih,Nat.mod_pow_succ,val,Nat.mul_comm,Nat.add_comm]

theorem addr_lt {u : ℕ → ℕ} (hu : ∀ j, u j < 3) (n : ℕ) :
    addr u n < 3^n := by
  induction n with
  | zero => simp [addr]
  | succ k ih =>
    have ht := Nat.mul_le_mul_right (3^k) (show u k ≤ 2 from Nat.le_of_lt_succ (hu k))
    rw [addr,Nat.pow_succ]
    omega

theorem addr_eq {u v : ℕ → ℕ} {n : ℕ}
    (e : ∀ j < n, u j = v j) : addr u n = addr v n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [addr,addr,e k (by omega),ih (fun j hj => e j (by omega))]

theorem addr_move {u v : ℕ → ℕ} {n i : ℕ} (hi : i < n) (hz : v i = 0)
    (e : ∀ j < n, j ≠ i → u j = v j) :
    addr u n = u i * 3^i + addr v n := by
  induction n with
  | zero => omega
  | succ k ih =>
    rw [addr, addr]
    by_cases h : i = k
    · subst k
      rw [hz, Nat.zero_mul, Nat.zero_add, addr_eq (u := u) (v := v) (n := i)
        (fun j _ => e j (by omega) (by omega))]
    · rw [e k (by omega) (Ne.symm h), ih (by omega) (fun j _ => e j (by omega))]
      omega

private theorem spread_bit {A w r a : ℕ} (ha : a < 3) (h : A.testBit r = true) :
    (spread w A).testBit (a*w + r) = true := by
  simp only [spread,Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,
    Bool.and_eq_true,decide_eq_true_eq]
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl|rfl|rfl
  · exact Or.inl (Or.inl (by simpa using h))
  · exact Or.inl (Or.inr (by simp [h]))
  · exact Or.inr (by simp [h])

private theorem combine_bit {A w r a : ℕ} (ha : a < 3)
    (h : A.testBit (a*w + r) = true) :
    (A ||| (A >>> w) ||| (A >>> (2*w))).testBit r = true := by
  simp only [Nat.testBit_or,Nat.testBit_shiftRight,Bool.or_eq_true]
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl|rfl|rfl
  · exact Or.inl (Or.inl (by simpa using h))
  · exact Or.inl (Or.inr (by simpa using h))
  · exact Or.inr h

theorem zeros_bit {u : ℕ → ℕ} {i n : ℕ} (hi : i < n) (hu : ∀ j, u j < 3)
    (hz : u i = 0) : (zerosAt i n).testBit (addr u n) = true := by
  induction n with
  | zero => omega
  | succ k ih =>
    rw [zerosAt,addr]
    split
    · have he : k = i := by omega
      subst k
      rw [hz,Nat.zero_mul,Nat.zero_add,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,
        decide_eq_true_eq]
      exact addr_lt hu i
    · exact spread_bit (hu k) (ih (by omega))

/-- The common address of a fibre has all its varying digits zero. -/
private def anchor (x h j : ℕ) : ℕ :=
  if val h j = 0 then val x j else 0

private theorem anchor_lt (x h j : ℕ) : anchor x h j < 3 := by
  unfold anchor
  split
  · exact val_bound x j
  · decide

private def falling (y h i k j : ℕ) : ℕ :=
  if j < k ∧ j ≠ i then anchor y h j else val y j

private theorem falling_lt (y h i k j : ℕ) : falling y h i k j < 3 := by
  unfold falling
  split
  · exact anchor_lt y h j
  · exact val_bound y j

private theorem reduce_bit {n T y : ℕ} (h i : ℕ)
    (hy : y < 3^n) (ht : T.testBit y = true) {k : ℕ} (hk : k ≤ n) :
    (reduceExcept n T h i k).testBit (addr (falling y h i k) n) = true := by
  induction k with
  | zero =>
    have he : addr (falling y h i 0) n = addr (val y) n :=
      addr_eq (fun j _ => by simp [falling])
    rw [reduceExcept,he,addr_val,Nat.mod_eq_of_lt hy]
    exact ht
  | succ k ih =>
    have ho : ∀ j < n, j ≠ k → falling y h i k j = falling y h i (k+1) j := by
      intro j _ hj
      have hu : j < k ↔ j < k+1 := by omega
      simp only [falling,hu]
    have he (e : k = i ∨ val h k = 0) :
        addr (falling y h i k) n = addr (falling y h i (k+1)) n := by
      apply addr_eq
      intro j hj
      by_cases eq : j = k
      · subst j
        rcases e with e|e <;> simp [falling,anchor,e]
      · exact ho _ hj eq
    have prev := ih (by omega)
    simp only [reduceExcept]
    by_cases hi : k = i
    · rw [ite_eq_left hi,← he (Or.inl hi)]
      exact prev
    rw [ite_eq_right hi]
    by_cases hm : val h k = 0
    · rw [ite_eq_left hm,← he (Or.inr hm)]
      exact prev
    have hz : falling y h i (k+1) k = 0 := by simp [falling,anchor,hi,hm]
    rw [ite_eq_right hm,Nat.testBit_and,Bool.and_eq_true]
    refine ⟨zeros_bit hk (falling_lt y h i (k+1)) hz,?_⟩
    rw [addr_move hk hz ho] at prev
    exact combine_bit (falling_lt ..) prev

theorem zerosAt_bit {i n x : ℕ} (hi : i < n) (hx : x < 3^n) (hz : val x i = 0) :
    (zerosAt i n).testBit x = true := by
  have hz' := zeros_bit hi (val_bound x) hz
  rwa [addr_val,Nat.mod_eq_of_lt hx] at hz'

private theorem reveal {n h i x y T : ℕ} (hi : i < n) (hm : val h i ≠ 0)
    (hy : y < 3^n) (ht : T.testBit y = true) (hf : Fixed n h x y) :
    (reduceExcept n T h i n).testBit (val y i * 3^i + addr (anchor x h) n) = true := by
  have ho : ∀ j < n, j ≠ i → falling y h i n j = anchor x h j := by
    intro j hj he
    by_cases hq : val h j = 0
    · simp [falling,hj,he,anchor,hq,hf j hj hq]
    · simp [falling,hj,he,anchor,hq]
  have hp := reduce_bit h i hy ht (le_refl n)
  have hz : anchor x h i = 0 := by simp [anchor,hm]
  rw [addr_move hi hz ho,show falling y h i n i = val y i by simp [falling]] at hp
  exact hp

private theorem enough_one {A w r : ℕ}
    (H : ∀ a < 3, A.testBit (a*w+r) = true) :
    (enough w 1 A).testBit r = true := by
  change (A &&& (A >>> w) &&& (A >>> (2*w))).testBit r = true
  simp only [Nat.testBit_and,Bool.and_eq_true,
    Nat.testBit_shiftRight]
  exact ⟨⟨by simpa using H 0 (by decide),by simpa using H 1 (by decide)⟩,
    H 2 (by decide)⟩

private theorem enough_two {A w r a b : ℕ} (ha : a < 3) (hb : b < 3) (hne : b ≠ a)
    (hA : A.testBit (a*w+r) = true) (hB : A.testBit (b*w+r) = true) :
    (enough w 2 A).testBit r = true := by
  simp only [enough,ite_eq_right (by decide : (2 : ℕ) ≠ 1),Nat.testBit_and,
    Bool.and_eq_true,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftRight]
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl|rfl|rfl <;>
    rcases (show b = 0 ∨ b = 1 ∨ b = 2 by omega) with rfl|rfl|rfl <;>
    first | contradiction | simp only [zero_mul,zero_add,one_mul] at hA hB
  all_goals simp [hA,hB]

private theorem check_bit {n h x T : ℕ} {U : ℕ → Prop} (hp : Local n h U)
    (inT : Within n T U) (hx : U x) {k : ℕ} (hk : k ≤ n) :
    (checkDigits n T h k).testBit (addr (anchor x h) n) = true := by
  induction k with
  | zero =>
    rw [checkDigits,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    exact addr_lt (anchor_lt x h) n
  | succ i ih =>
    have prev := ih (by omega)
    simp only [checkDigits]
    by_cases hm : val h i = 0
    · rw [ite_eq_left hm]
      exact prev
    simp only [ite_eq_right hm,Nat.testBit_and,Bool.and_eq_true]
    refine ⟨⟨prev,zeros_bit hk (anchor_lt x h) (by simp [anchor,hm])⟩,?_⟩
    have hline := hp x hx i hk
    have H (y : ℕ) (hy : U y) := reveal (x := x) hk hm (inT y hy).1 (inT y hy).2
    rcases (show val h i = 1 ∨ val h i = 2 by have := val_bound h i; omega) with hv|hv
    · rw [hv]
      apply enough_one
      intro a ha
      obtain ⟨y,hy,hf,he⟩ := hline.1 hv a ha
      rw [← he]
      exact H y hy hf
    · rw [hv]
      obtain ⟨y,hy,hf,he⟩ := hline.2 hv
      exact enough_two (val_bound x i) (val_bound y i) he
        (H x hx (fun _ _ _ => rfl)) (H y hy hf)

/-- Broadcast the result at the common address to the original word. -/
private def rising (x h k j : ℕ) : ℕ :=
  if j < k then val x j else anchor x h j

private theorem restore_bit {x n h S : ℕ}
    (H : S.testBit (addr (anchor x h) n) = true) {k : ℕ} (hk : k ≤ n) :
    (restore S h k).testBit (addr (rising x h k) n) = true := by
  induction k with
  | zero =>
    have he : addr (rising x h 0) n = addr (anchor x h) n :=
      addr_eq (fun j _ => by simp [rising])
    rw [restore,he]
    exact H
  | succ k ih =>
    have ho : ∀ j < n, j ≠ k → rising x h (k+1) j = rising x h k j := by
      intro j _ hj
      have hu : j < k ↔ j < k+1 := by omega
      simp only [rising,hu]
    have prev := ih (by omega)
    simp only [restore]
    by_cases hm : val h k = 0
    · have he : addr (rising x h (k+1)) n = addr (rising x h k) n := by
        apply addr_eq
        intro j hj
        by_cases eq : j = k
        · subst j
          simp [rising,anchor,hm]
        · exact ho _ hj eq
      rw [ite_eq_left hm,he]
      exact prev
    have hz : rising x h k k = 0 := by simp [rising,anchor,hm]
    rw [ite_eq_right hm,addr_move hk hz ho,show rising x h (k+1) k = val x k by simp [rising]]
    exact spread_bit (val_bound x k) prev

/-- Every attainable input survives the local fibre test. No independence
of the varying digits of an attainable input is required. -/
theorem project {n T h : ℕ} {U : ℕ → Prop} (hp : Local n h U)
    (inT : Within n T U) : Within n (projection n T h) U := by
  intro x hx
  obtain ⟨hl,ht⟩ := inT x hx
  refine ⟨hl,?_⟩
  rw [projection,Nat.testBit_and,Bool.and_eq_true]
  refine ⟨ht,?_⟩
  have hs := restore_bit (check_bit hp inT hx (le_refl n)) (le_refl n)
  have he : addr (rising x h n) n = addr (val x) n :=
    addr_eq (fun j hj => by simp [rising,hj])
  rwa [he,addr_val,Nat.mod_eq_of_lt hl] at hs

theorem zerosAt_shift {i n x : ℕ} (hi : i < n) (hx : x < 3^n) :
    (zerosAt i n <<< (val x i * 3^i)).testBit x = true := by
  let u := fun j => if j = i then 0 else val x j
  have hz : u i = 0 := by simp [u]
  have hu : ∀ j, u j < 3 := by
    intro j
    unfold u
    split
    · decide
    · exact val_bound x j
  have he := addr_move (u := val x) hi hz (fun j _ hj => by simp [u,hj])
  rw [addr_val,Nat.mod_eq_of_lt hx] at he
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨by omega,?_⟩
  rw [show x - val x i * 3^i = addr u n by omega]
  exact zeros_bit hi hu hz

end Chroma.Oct.Fiber
end

/- OctProjectData -/
section
namespace Chroma.Oct.Fiber

/-- The list is ordered by total multiplicity and then code. -/
private def optionCodes : ℕ → List ℕ
  | 7 => [91,111,40,172,192,121,202]
  | 10 => [274,514,283,517,523,526]
  | 11 => [216,256,498,499]
  | 15 => [28,244,270,486,85,91,271,487,513,40,94,112,118,166,172,256,282,328,334,360,498,514,576,121,175,193,199,283,337,355,361,363,409,415,441,499,525,571,577,579,603,657,202,364,418,436,442,444,526,580,598,604,606,652,658,660,684]
  | 18 => [192,216,282,306,414,516,540,648,193,217,219,283,307,309,363,387,415,517,525,541,543,549,597,621,649,657,220,310,364,388,390,444,468,526,544,550,552,598,606,622,624,630,658,678,702]
  | 25 => [334,414,568,648,337,415,417,571,577,649,651,657,418,580,652,658,660]
  | 30 => [414,648,337,571,657,418,580,652]
  | 35 => [40,48,64,72,648,49,67,73,75,76]
  | 36 => [112,139,193,220]
  | 40 => [271,352,514,595]
  | 43 => [364]
  | 45 => [136,216,306,334,414,540,568,648,139,217,219,309,337,361,415,417,441,543,549,571,577,595,649,651,657,675,220,364,388,418,442,444,468,552,580,598,604,622,652,658,660,676,678,684,702]
  | 53 => [246,486,489,118,121,361,364,604]
  | 56 => [64,72,172,180,216,334,342,378,496,504,540,648,73,175,181,183,199,207,219,337,343,345,361,369,381,415,423,459,499,505,507,523,531,543,577,585,621,184,202,208,210,226,234,346,364,370,372,388,396,418,424,426,442,450,462,508,526,532,534,550,558,580,586,588,604,612,624,658,666,702]
  | 57 => [13]
  | 59 => [37,336,498,355,361,517,523,579,364,526,598,604]
  | 61 => [40,48,64,72,49,67,73,75,76,702]
  | 63 => [118,274,336,517,579,364]
  | 64 => [741,280,514,760,822,1218,1470,1486,1944,361,523,595,769,841,1003,1227,1299,1489,1495,1551,1567,1729,1947,1953,2025,604,850,1012,1084,1246,1308,1498,1570,1576,1732,1738,1810,1956,1972,2028,2034]
  | 65 => [336,417,579,660]
  | 67 => [1458,93,111,757,765,973,981,112,120,280,328,336,766,822,840,982,1000,1008,1056,1468,1486,1494,1702,1710,1728,121,337,355,363,823,841,849,1009,1057,1065,1083,1495,1543,1551,1569,1711,1729,1737,1785,364,850,1066,1084,1092,1552,1570,1578,1738,1786,1794,1812]
  | 69 => [336,352,766,1486,1782,355,361,1081,1495,1785,1791,364,1084,1090,1794,1810]
  | 70 => [280,514,822,838,1296,1470,1486,1944,523,841,847,1081,1299,1305,1489,1495,1551,1567,1729,1947,1953,2025,850,1084,1090,1308,1324,1498,1570,1576,1732,1738,1810,1956,1972,2028,2034]
  | 71 => [174,190,336,352,498,514,648,766,1486,1620,1782,1944,193,199,355,361,417,433,517,523,579,595,919,1081,1243,1495,1623,1629,1785,1791,1863,1947,1953,2025,202,364,436,442,526,598,604,660,676,922,928,1084,1090,1162,1246,1252,1324,1632,1648,1794,1810,1866,1872,1956,1972,2028,2034,2106]
  | 72 => [336,576,760,846,1242,1462,1548,1944,579,847,849,1089,1243,1245,1489,1549,1551,1575,1791,1945,1947,1971,850,1090,1092,1246,1332,1552,1576,1578,1792,1794,1818,1948,1972,1974,2034]
  | 73 => [274,336,514,576,766,1486,1704,1944,283,355,517,523,579,595,1003,1243,1495,1713,1785,1947,1953,2025,364,526,598,604,1012,1084,1246,1252,1324,1732,1794,1956,1972,2028,2034]
  | 74 => [336,414,570,648,760,918,1008,1242,1462,1620,1710,1944,417,579,651,657,919,921,1009,1011,1089,1243,1245,1251,1323,1489,1621,1623,1647,1711,1713,1737,1791,1945,1947,1953,1971,2025,660,922,1012,1090,1092,1170,1246,1252,1254,1324,1326,1332,1404,1624,1648,1650,1714,1738,1740,1792,1794,1818,1872,1948,1954,1956,1972,1974,1980,2026,2028,2034,2052,2106]
  | 78 => [282,814,525,1543,1090]
  | 79 => [64,72,172,180,216,256,264,300,408,496,504,540,648,73,181,199,207,265,283,291,337,345,381,499,505,507,523,531,543,577,585,621,651,208,226,234,292,310,318,346,364,372,418,426,462,508,526,532,534,550,558,580,586,588,604,612,624,658,666,702]
  | 80 => [336,766,2278,3024,579,1495,2443,2515,3753,4465,5211,1084,2524,2686,2758,3034,3190,3198,3736,4630,4702,5940]
  | 81 => [4,28,30,244,246,270,486,31,247,271,273,487,489,513,274,490,514,516,3006,5832,517,3007,3009,3033,3249,3735,5193,5833,5835,5859,6075,3010,3034,3036,3250,3252,3276,3492,3736,3738,3762,3978,5194,5196,5220,5436,5836,5860,5862,5922,6076,6078,6102,6318]
  | 82 => [112,192,568,648,820,900,984,1224,1540,1620,1704,1944,193,571,595,649,651,675,823,847,901,903,927,1063,1143,1227,1543,1549,1567,1621,1623,1629,1647,1713,1783,1863,1947,1953,598,652,676,678,850,904,928,930,1066,1090,1144,1146,1170,1306,1386,1552,1570,1576,1624,1630,1632,1648,1650,1656,1786,1792,1810,1864,1866,1872,1890,1956,2026,2106]
  | _ => []

/-- Candidate vectors for a branch, paired with the surviving fibre masks. -/
def options (k : ℕ) : List (ℕ × ℕ) :=
  let n := (slots (sheet k).rows ((planY k).getD 0)).length
  (optionCodes k).map fun h => (h, projection n (misses k) h)


/-- Traverse all multiplicity vectors, adding one ternary place at a time. -/
private def visit (cap : ℕ → ℕ) (P : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, t, s => P t s
  | i+1, t, s =>
    everyIndex (fun a => visit cap P i (t+a*3^i) (s+a)) (cap i+1)

private theorem visited {cap : ℕ → ℕ} {P : ℕ → ℕ → Bool} {n t s h : ℕ}
    (ok : visit cap P n t s = true)
    (hc : ∀ i < n, val h i ≤ cap i) :
    P (t + addr (val h) n) (s + ∑ i ∈ Finset.range n, val h i) = true := by
  induction n generalizing t s with
  | zero => simpa [addr,visit] using ok
  | succ i ih =>
    rw [visit,everyIndex_iff] at ok
    have hh := ih (ok (val h i) (Nat.lt_succ_of_le (hc i (by omega))))
      (fun j hj => hc j (by omega))
    rw [addr,← Nat.add_assoc,Finset.sum_range_succ,
      Nat.add_comm (∑ j ∈ Finset.range i, val h j),← Nat.add_assoc]
    exact hh

private def codeTest (k y : ℕ) : Bool :=
  let r := (sheet k).rows
  let u := slots r y
  let cap := fun i => 3 - (typed r (u.getD i 0)).card
  let M := fun h => projection u.length (misses k) h
  (optionCodes k).all (fun h => M h != 0) &&
    visit cap (fun h s =>
      decide (s < 2) || decide (6 < s) || (M h == 0) || (optionCodes k).contains h)
      u.length 0 0

private def projectTest (k : ℕ) : Bool :=
  match planY k with
  | none => true
  | some y => codeTest k y

private theorem projection20 : everyIndex projectTest 20 = true :=
  by decide +kernel

private theorem projection40 : everyIndex projectTest 40 = true :=
  moreInkChecks (b := 20) projection20 (by decide +kernel)

private theorem projection60 : everyIndex projectTest 60 = true :=
  moreInkChecks (b := 20) projection40 (by decide +kernel)

private theorem projection72 : everyIndex projectTest 72 = true :=
  moreInkChecks (b := 12) projection60 (by decide +kernel)

private theorem projection78 : everyIndex projectTest 78 = true :=
  moreInkChecks (b := 6) projection72 (by decide +kernel)

private theorem projection81 : everyIndex projectTest 81 = true :=
  moreInkChecks (b := 3) projection78 (by decide +kernel)

private theorem projection84 : everyIndex projectTest 84 = true :=
  moreInkChecks (b := 3) projection81 (by decide +kernel)

private theorem test_for {k y : ℕ} (hk : k < 84) (hy : planY k = some y) :
    codeTest k y = true := by
  have H := (everyIndex_iff _ _).mp projection84 k hk
  simpa only [projectTest,hy] using H

/-- An admissible branch over a nonempty attainable set occurs in the list,
with a mask containing that whole set. -/
theorem option_mem {k y h n : ℕ} {U : ℕ → Prop}
    (hk : k < 84) (hy : planY k = some y) (hn : n = (slots (sheet k).rows y).length)
    (hs : h < 3^n)
    (hcap : ∀ i < n, val h i ≤ 3 - (typed (sheet k).rows
      ((slots (sheet k).rows y).getD i 0)).card)
    (hm : 2 ≤ ∑ i ∈ Finset.range n, val h i)
    (hu : (∑ i ∈ Finset.range n, val h i) ≤ 6)
    (hx : ∃ x, U x) (input : Within n (misses k) U) (hl : Local n h U) :
    ∃ m, (h,m) ∈ options k ∧ Within n m U := by
  subst n
  have projected := project hl input
  refine ⟨_,?_,projected⟩
  have H := test_for hk hy
  simp only [codeTest,Bool.and_eq_true] at H
  have found := visited H.2 hcap
  simp only [Nat.zero_add,addr_val,Nat.mod_eq_of_lt hs,Bool.or_eq_true,decide_eq_true_eq,
    beq_iff_eq,List.contains_iff_mem] at found
  rcases found with ((lo|hi)|empty)|member
  · exact False.elim (Nat.not_lt_of_ge hm lo)
  · exact False.elim (Nat.not_lt_of_ge hu hi)
  · obtain ⟨x,hx⟩ := hx
    have hbit := (projected x hx).2
    rw [empty,Nat.zero_testBit] at hbit
    exact False.elim ((by decide : false ≠ true) hbit)
  · simp only [options,hy,Option.getD_some,List.mem_map]
    exact ⟨h,member,rfl⟩

theorem option_nonzero {k y h m : ℕ} (hk : k < 84) (hy : planY k = some y)
    (hm : (h,m) ∈ options k) : m ≠ 0 := by
  have H := test_for hk hy
  simp only [codeTest,Bool.and_eq_true] at H
  simp only [options,hy,Option.getD_some,List.mem_map,Prod.mk.injEq] at hm
  obtain ⟨a,ha,_,rfl⟩ := hm
  exact bne_iff_ne.mp (List.all_eq_true.mp H.1 a ha)

end Chroma.Oct.Fiber
end

/- OctCloseDef -/
section
namespace Chroma.Oct.Fiber
namespace BlockOrbit

/-- Pull a bit set back along a change of one digit, of place value w.
The mask z selects the starting block of each triple of blocks. -/
def shuffle (T z w : ℕ) (p : ℕ → ℕ) : ℕ :=
  let part := fun j => (T >>> (p j * w)) &&& z
  part 0 ||| (part 1 <<< w) ||| (part 2 <<< (2*w))

/-- A change of colours on one branch acts on its own contribution x-d. -/
def move (h d a b x : ℕ) : ℕ := (d + a * ((x + 3 - d) % 3) + b * h) % 3

def pull (n T h D a b : ℕ) : ℕ → ℕ
  | 0 => T
  | i+1 =>
    let S := pull n T h D a b i
    if val h i = 0 then S else
    shuffle S (zerosAt i n) (3^i) (move (val h i) (val D i) a b)

end BlockOrbit

/-- The parent colour can be forgotten. One nonidentity translation and
at least two reflections must be possible, all on the same input. -/
def orbitFree (n T h D : ℕ) : ℕ :=
  let hit := fun a b => BlockOrbit.pull n T h D a b n
  let s := T &&& (hit 1 1 ||| hit 1 2)
  if s = 0 then 0 else
  let A := hit 2 0
  let B := hit 2 1
  let C := hit 2 2
  s &&& ((A &&& B) ||| ((A ||| B) &&& C))

end Chroma.Oct.Fiber

namespace Chroma.Oct.Coarse
open Chroma.Oct.Fiber

def alone (n : ℕ) (groups : List ℕ) : Bool :=
  (List.range n).all fun i => (groups.filter fun g => val g i != 0).length ≤ 1

def clears (n d : ℕ) : List ℕ → ℕ → Bool
  | [], T => T == 0
  | g::gs, T =>
    let R := orbitFree n T g d
    R == 0 || clears n d gs (projection n R g)

def close (n q : ℕ) (h : Bool) (B : Links) (groups : List ℕ) (T : ℕ) : Bool :=
  alone n groups && clears n (contribution q h B n) groups T

end Chroma.Oct.Coarse
end

/- OctClose -/
section
namespace Chroma.Oct.Fiber.BlockOrbit

private theorem shuffle_bit {T z w r i : ℕ} {p : ℕ → ℕ} (hi : i < 3)
    (hz : z.testBit r = true) (ht : T.testBit (p i * w + r) = true) :
    (shuffle T z w p).testBit (i*w + r) = true := by
  have hp : ((T >>> (p i * w)) &&& z).testBit r = true := by
    rw [Nat.testBit_and,Nat.testBit_shiftRight,ht,hz]; rfl
  simp only [shuffle,Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,
    Bool.and_eq_true,decide_eq_true_eq]
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
  · exact Or.inl (Or.inl (by simpa using hp))
  · exact Or.inl (Or.inr (by simp [hp]))
  · exact Or.inr (by simp [hp])

/-- After i steps the low i digits are taken from x, and the others from y. -/
theorem pull_bit {n T h D a b x y : ℕ} (hx : x < 3^n) (hy : y < 3^n)
    (ht : T.testBit y = true) (hf : Fixed n h x y)
    (hv : ∀ i < n, val h i ≠ 0 → val y i = move (val h i) (val D i) a b (val x i)) :
    (pull n T h D a b n).testBit x = true := by
  let stage := fun i j => if j < i then val x j else val y j
  have go (k : ℕ) (hk : k ≤ n) :
      (pull n T h D a b k).testBit (addr (stage k) n) = true := by
    induction k with
    | zero =>
      rw [pull,show stage 0 = val y by funext j; simp [stage],addr_val,Nat.mod_eq_of_lt hy]
      exact ht
    | succ i ih =>
      have prev := ih (by omega)
      let u := fun j => if j = i then 0 else stage i j
      have hz : u i = 0 := by simp [u]
      have hu : ∀ j, u j < 3 := by
        intro j
        simp only [u,stage]
        split
        · decide
        · split <;> exact Nat.mod_lt _ (by decide)
      have pre : addr (stage i) n = val y i * 3^i + addr u n := by
        rw [addr_move hk hz (fun j _ hj => by simp [u,hj])]
        simp [stage]
      have post : addr (stage (i+1)) n = val x i * 3^i + addr u n := by
        have he : ∀ j < n, j ≠ i → stage (i+1) j = u j := by
          intro j _ hj
          have hl : j < i+1 ↔ j < i := by omega
          simp [u,hj,stage,hl]
        rw [addr_move hk hz he]
        simp [stage]
      rw [pre] at prev
      rw [post]
      simp only [pull]
      split
      · rename_i h0
        rwa [hf i hk h0] at prev
      · rename_i h0
        apply shuffle_bit (Nat.mod_lt _ (by decide)) (zeros_bit hk hu hz)
        rwa [hv i hk h0] at prev
  have e : addr (stage n) n = addr (val x) n := addr_eq (fun j hj => by simp [stage,hj])
  have done := go n (le_refl _)
  rwa [e,addr_val,Nat.mod_eq_of_lt hx] at done

end Chroma.Oct.Fiber.BlockOrbit

namespace Chroma.Oct.Fiber

theorem orbitFree_sound {n T h c D : ℕ} {U : ℕ → Prop}
    (ha : Affine n h c D U) (inT : Within n T U) : Within n (orbitFree n T h D) U := by
  intro x hx
  obtain ⟨f,_,_,hp⟩ := ha x hx
  obtain ⟨hl,ht⟩ := inT x hx
  let hit := fun a b => BlockOrbit.pull n T h D a b n
  have edge (a b : ℕ) (ha : a = 1 ∨ a = 2) (hb : b < 3) (hc : (a*f+b) % 3 ≠ c) :
      (hit a b).testBit x = true := by
    obtain ⟨y,hy,hs,he⟩ := hp a ha b hb hc
    obtain ⟨yl,yt⟩ := inT y hy
    exact BlockOrbit.pull_bit hl yl yt hs he
  have tr : (T &&& (hit 1 1 ||| hit 1 2)).testBit x = true := by
    rw [Nat.testBit_and,Bool.and_eq_true,Nat.testBit_or,Bool.or_eq_true]
    refine ⟨ht,?_⟩
    by_cases h1 : (f+1) % 3 = c
    · exact Or.inr (edge 1 2 (Or.inl rfl) (by decide) (by omega))
    · exact Or.inl (edge 1 1 (Or.inl rfl) (by decide) (by omega))
  refine ⟨hl,?_⟩
  simp only [orbitFree]
  split
  · rename_i e
    rw [show T &&& (hit 1 1 ||| hit 1 2) = 0 from e,Nat.zero_testBit] at tr
    contradiction
  · rw [Nat.testBit_and,Bool.and_eq_true]
    refine ⟨tr,?_⟩
    simp only [Nat.testBit_or,Nat.testBit_and,Bool.and_eq_true,Bool.or_eq_true]
    by_cases h0 : (2*f) % 3 = c
    · exact Or.inr ⟨Or.inr (edge 2 1 (Or.inr rfl) (by decide) (by omega)),
        edge 2 2 (Or.inr rfl) (by decide) (by omega)⟩
    have m := edge 2 0 (Or.inr rfl) (by decide) (by omega)
    by_cases h1 : (2*f+1) % 3 = c
    · exact Or.inr ⟨Or.inl m,edge 2 2 (Or.inr rfl) (by decide) (by omega)⟩
    · exact Or.inl ⟨m,edge 2 1 (Or.inr rfl) (by decide) h1⟩

end Chroma.Oct.Fiber

namespace Chroma.Oct.Coarse
open Chroma.Oct.Fiber

theorem contribution_perm {B D : Links} (perm : B.Perm D) (q : ℕ) (h : Bool) (n : ℕ) :
    contribution q h B n = contribution q h D n := by
  have e : sums q h B = sums q h D := by
    funext i
    exact (((perm.filter (fun x => x.1 == i)).map Prod.snd).map (column q h)).sum_eq
  rw [contribution,contribution,e]

private theorem clears_sound {n d T : ℕ} {U : ℕ → Prop} {gs : List ℕ}
    (ex : ∃ x, U x)
    (laws : ∀ z ∈ gs, Local n z U ∧ ∃ c, Affine n z c d U)
    (inT : Within n T U) (ok : clears n d gs T = true) : False := by
  have nz (m : ℕ) (hh : Within n m U) (ez : m == 0) : False := by
    obtain ⟨x,hx⟩ := ex
    have e := (hh x hx).2
    rw [beq_iff_eq.mp ez,Nat.zero_testBit] at e
    contradiction
  induction gs generalizing T with
  | nil => exact nz T inT ok
  | cons g gs ih =>
    obtain ⟨lp,c,ha⟩ := laws g (List.mem_cons_self ..)
    have ho := orbitFree_sound ha inT
    simp only [clears,Bool.or_eq_true] at ok
    exact ih (fun z hz => laws z (List.mem_cons_of_mem _ hz))
      (project lp ho) (ok.resolve_left (nz _ ho))

theorem close_sound {n q : ℕ} {h : Bool} {D B A : Links} {groups : List ℕ}
    {T M : ℕ} {U : ℕ → Prop} (act : Active n M q h D A U) (perm : B.Perm D)
    (groups_eq : A.map Prod.fst = groups) (inT : Within n T U)
    (ok : close n q h B groups T = true) : False := by
  subst groups
  rw [close,Bool.and_eq_true,contribution_perm perm] at ok
  have hs : Solo n A := by
    intro i hi
    have h1 := List.all_eq_true.mp ok.1 i (List.mem_range.mpr hi)
    rw [decide_eq_true_eq,List.filter_map,List.length_map] at h1
    exact h1
  refine clears_sound act.exists_point ?_ inT ok.2
  intro z hz
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hz
  exact ⟨act.local_ok p hp,column q h p.2,act.orbit_ok hs p hp⟩

end Chroma.Oct.Coarse
end

/- OctGroups -/
section
namespace Chroma.Oct.Coarse
open Finset Chroma.Oct.Fiber

/-- An ordered list of branch incidence vectors, with a mask of possible words. -/
abbrev Groups := List ℕ × ℕ

def usage (g : List ℕ) (i : ℕ) := (g.map fun a => val a i).sum

def weight (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => weight a n + val a n

def charge (n : ℕ) (A : Links) : ℕ :=
  (A.map fun a => words n a.1 - 1).sum

/-- Assemble the vectors in order. The extra cost of each branch is its
number of marks minus the single socket it occupies. -/
def packets (n : ℕ) (cap : ℕ → ℕ) (opt : Links) (T : ℕ) : ℕ → ℕ → List Groups
  | _, 0 => [([],T)]
  | 0, _+1 => []
  | fuel+1, d+1 =>
    opt.flatMap fun z =>
      let c := weight z.1 n - 1
      if d+1 < c then [] else
      (packets n cap opt T fuel (d+1-c)).filterMap fun p =>
        let t := p.2 &&& z.2
        if t = 0 then none else
        let g := z.1 :: p.1
        if p.1.isEmpty || (List.range n).all (fun i => usage g i ≤ cap i)
          then some (g,t) else none

/-- Ordered subsets of the allowed odd positions. -/
def budsets (q : ℕ) (h : Bool) : List (List ℕ) :=
  if h then [[]] else
  ((List.range q).filter fun i => decide (2 ≤ i ∧ i % 2 = 1)).sublists

theorem within_meet {n t u : ℕ} {U : ℕ → Prop} (ht : Within n t U) (hu : Within n u U) :
    Within n (t &&& u) U := by
  intro x hx
  exact ⟨(ht _ hx).1,by simp only [Nat.testBit_and,(ht _ hx).2,(hu _ hx).2,Bool.and_self]⟩

theorem within_nonzero {n t : ℕ} {U : ℕ → Prop} (hu : ∃ x, U x) (ht : Within n t U) :
    t ≠ 0 := by
  obtain ⟨x,hx⟩ := hu
  have b := (ht x hx).2
  rintro rfl
  simp at b

private theorem weight_words (a n : ℕ) : weight a n = words n a := by
  induction n with
  | zero => simp [weight,words]
  | succ n ih => rw [weight,ih,words,words,sum_range_succ]

theorem usage_map (A : Links) (i : ℕ) : usage (A.map Prod.fst) i = loadAt A i := by
  simp [usage,loadAt,Function.comp_def]

theorem packets_mem {n T fuel : ℕ} {U : ℕ → Prop} {cap : ℕ → ℕ} {opt A : Links}
    (hu : ∃ x, U x) (ht : Within n T U)
    (ho : ∀ z ∈ A, ∃ m, (z.1,m) ∈ opt ∧ Within n m U)
    (hm : ∀ z ∈ A, 2 ≤ words n z.1)
    (hc : ∀ i < n, loadAt A i ≤ cap i)
    (hf : charge n A ≤ fuel) :
    ∃ M, (A.map Prod.fst,M) ∈ packets n cap opt T fuel (charge n A) ∧ Within n M U := by
  induction A generalizing fuel with
  | nil => exact ⟨T,by simp [charge,packets],ht⟩
  | cons a A ih =>
    have w := hm a List.mem_cons_self
    obtain ⟨m,om,hM⟩ := ho a List.mem_cons_self
    have e : charge n (a::A) = words n a.1 - 1 + charge n A := by simp [charge]
    rw [e] at hf
    cases fuel with
    | zero => omega
    | succ f =>
      have cl (i : ℕ) (hi : i < n) : loadAt A i ≤ cap i := by
        have e := hc i hi
        simp only [loadAt,List.map_cons,List.sum_cons] at *
        omega
      obtain ⟨M,hP,hT⟩ := ih (fun z hz => ho z (List.mem_cons_of_mem _ hz))
        (fun z hz => hm z (List.mem_cons_of_mem _ hz)) cl (show charge n A ≤ f by omega)
      have both := within_meet hT hM
      refine ⟨M &&& m,?_,both⟩
      obtain ⟨d,hd⟩ := Nat.exists_eq_succ_of_ne_zero (show charge n (a::A) ≠ 0 by omega)
      rw [hd,packets]
      apply List.mem_flatMap.mpr
      refine ⟨(a.1,m),om,?_⟩
      have he : d + 1 - (words n a.1 - 1) = charge n A := by omega
      simp only [weight_words,ite_eq_right (show ¬d+1 < words n a.1-1 by omega),he]
      apply List.mem_filterMap.mpr
      refine ⟨(A.map Prod.fst,M),hP,?_⟩
      have good : (List.range n).all (fun i => usage (a.1::A.map Prod.fst) i ≤ cap i) = true := by
        apply List.all_eq_true.mpr
        intro i hi
        rw [decide_eq_true_eq]
        change usage ((a::A).map Prod.fst) i ≤ cap i
        rw [usage_map]
        exact hc i (List.mem_range.mp hi)
      simp [within_nonzero hu both,good]

private theorem sublist_sorted {a b : List ℕ} (ha : a.Pairwise (· < ·))
    (hb : b.Pairwise (· < ·)) (sub : a ⊆ b) : a.Sublist b := by
  induction b generalizing a with
  | nil => simpa using sub
  | cons x b ih =>
    obtain ⟨_,hp⟩ := List.pairwise_cons.mp hb
    by_cases hx : x ∈ a
    · cases a with
      | nil => contradiction
      | cons y a =>
        obtain ⟨hy,hs⟩ := List.pairwise_cons.mp ha
        have e : y = x := by
          rcases List.mem_cons.mp (sub List.mem_cons_self) with e|h
          · exact e
          have le := (List.pairwise_cons.mp hb).1 y h
          rcases List.mem_cons.mp hx with e|h'
          · exact e.symm
          exact (not_lt_of_ge le.le (hy x h')).elim
        subst y
        apply List.Sublist.cons_cons _ (ih hs (by exact hp) ?_)
        intro z hz
        exact (List.mem_cons.mp (sub (List.mem_cons_of_mem _ hz))).resolve_left (hy z hz).ne'
    exact List.Sublist.cons _ (ih ha hp (fun _ h => (List.mem_cons.mp (sub h)).resolve_left
      (fun e => hx (e ▸ h))))

variable {R : Table} {y q : ℕ} {h : Bool} {N : List ℕ} {D A : Links}

theorem Fit.mem_budsets (fit : Fit R y q h N D A) : N ∈ budsets q h := by
  cases h with
  | true =>
    have hz : N = [] := by
      cases N with
      | nil => rfl
      | cons x xs => exact Bool.noConfusion (fit.buds x List.mem_cons_self).2.2.2
    simp [budsets,hz]
  | false =>
    rw [budsets,ite_eq_right (by decide),List.mem_sublists]
    refine sublist_sorted fit.order (List.pairwise_lt_range.filter _) ?_
    intro i hi
    obtain ⟨hi0,hi1,hi2,_⟩ := fit.buds i hi
    exact List.mem_filter.mpr ⟨List.mem_range.mpr hi1,decide_eq_true ⟨hi0,hi2⟩⟩

private theorem unchosen (s N : List ℕ) (hs : s.Nodup) (hn : N.Nodup) (sub : N ⊆ s) :
    (s.filter fun i => decide (i ∉ N)).length + N.length = s.length := by
  let p := fun i : ℕ => decide (i ∈ N)
  have e : (s.filter p).Perm N := by
    apply (List.perm_ext_iff_of_nodup (hs.filter _) hn).mpr
    simp only [List.mem_filter,p,decide_eq_true_eq]
    exact fun _ => ⟨And.right,fun a => ⟨sub a,a⟩⟩
  have h := (List.filter_append_perm p s).length_eq
  rw [List.length_append,e.length_eq] at h
  simpa only [p,decide_not,Nat.add_comm] using h

theorem Fit.seats_length (fit : Fit R y q h N D A) :
    (seats q h N).length + 2 = room q h + N.length := by
  have hq := fit.size
  have diff : ((hand q h).filter fun i => decide (i ∉ N)).length + N.length + 2 = room q h := by
    cases h with
    | true =>
      have hz : N = [] := by simpa [budsets] using fit.mem_budsets
      simp [hz,hand,room]
      omega
    | false =>
      have sub : N ⊆ hand q false := by
        intro i hi
        obtain ⟨h0,h1,_,_⟩ := fit.buds i hi
        simp only [hand,Bool.false_eq_true,ite_false,List.nil_append,List.append_nil,
          List.range_eq_range',List.drop_range',List.mem_range']
        exact ⟨i-2,by omega,by omega⟩
      have nodup : (hand q false).Nodup := by
        simp only [hand,Bool.false_eq_true,ite_false,List.nil_append,List.append_nil]
        exact List.nodup_range.drop
      rw [unchosen _ N nodup fit.order.nodup sub]
      simp [hand,room]
      omega
  simp only [seats,List.length_append,List.length_flatMap,List.length_cons,
    List.length_nil,List.map_const',List.sum_replicate,List.length_range,smul_eq_mul]
  omega

private theorem direct_length (n : ℕ) (D : Links) (hd : ∀ d ∈ D, d.1 < n) :
    ∑ i ∈ range n, (direct D i).length = D.length := by
  induction D with
  | nil => simp [direct]
  | cons d D ih =>
    have hi := hd d List.mem_cons_self
    have e (i : ℕ) : (direct (d::D) i).length =
        (if i = d.1 then 1 else 0) + (direct D i).length := by
      by_cases he : d.1 = i
      · subst i; simp [direct,add_comm]
      · simp [direct,he,Ne.symm he]
    simp_rw [e]
    rw [sum_add_distrib,ih (fun _ h => hd _ (List.mem_cons_of_mem _ h)),sum_ite_eq']
    simp [hi,add_comm]

private theorem load_sum (n : ℕ) (A : Links) (hm : ∀ z ∈ A, 2 ≤ words n z.1) :
    ∑ i ∈ range n, loadAt A i = A.length + charge n A := by
  induction A with
  | nil => simp [charge,loadAt]
  | cons a A ih =>
    have hi := hm a List.mem_cons_self
    have e (i : ℕ) : loadAt (a::A) i = val a.1 i + loadAt A i := by simp [loadAt]
    have e' : charge n (a::A) = words n a.1 - 1 + charge n A := by simp [charge]
    simp_rw [e]
    rw [sum_add_distrib,ih (fun _ h => hm _ (List.mem_cons_of_mem _ h)),e',List.length_cons]
    unfold words at *
    omega

theorem Fit.balance (fit : Fit R y q h N D A) :
    total R y = room q h + N.length + charge (slots R y).length A := by
  have p := fit.perm.length_eq
  rw [List.length_append,List.length_map,List.length_map] at p
  have s := fit.seats_length
  rw [total,sum_congr rfl (show ∀ i ∈ range (slots R y).length, width R y i =
    (direct D i).length + loadAt A i from fun i hi => (fit.count i (mem_range.mp hi)).symm),
    sum_add_distrib,direct_length _ _ fit.inside,load_sum _ _ (fun z hz => (fit.bound z hz).2)]
  omega

end Chroma.Oct.Coarse
end

/- OctCoarseOne -/
section
namespace Chroma.Oct.Coarse
open Chroma.Oct.Fiber

/-- Choices at a single coordinate. Distinct seat names are required even when
a seat occurs twice, because two links to the same vertex would coincide. -/
def oneSeats (s : List ℕ) (r : ℕ) : List (List ℕ) :=
  let L := s.dedup
  if r = 0 then [[]] else if r = 1 then L.map fun a => [a]
  else if r = 2 then L.flatMap fun a =>
    (L.filter fun b => a < b).map fun b => [a,b]
  else []

/-- Only a coordinate supplied entirely by direct links has a fixed digit. -/
def oneMask (n q : ℕ) (h : Bool) (i r c T : ℕ) (l : List ℕ) : ℕ :=
  if r = c then T &&& (zerosAt i n <<< (((l.map (column q h)).sum % 3) * 3^i))
  else T

def one (n q : ℕ) (h : Bool) (s : List ℕ) (i r c T : ℕ) : List (List ℕ × ℕ) :=
  (oneSeats s r).filterMap fun l =>
    let M := oneMask n q h i r c T l
    if M = 0 then none else some (l,M)

end Chroma.Oct.Coarse
end

/- OctCoarseOneProof -/
section
namespace Chroma.Oct.Coarse
open Chroma.Oct.Fiber

variable {D : Links} {n q i r c T : ℕ} {h : Bool} {s : List ℕ} {U : ℕ → Prop}

theorem direct_mem {u : ℕ} : u ∈ direct D i ↔ (i,u) ∈ D := by
  constructor
  · intro hu
    obtain ⟨⟨j,v⟩,hp,he⟩ := List.mem_map.mp hu
    obtain ⟨hp,hi⟩ := List.mem_filter.mp hp
    change v = u at he
    have hj : j = i := beq_iff_eq.mp hi
    rwa [← hj,← he]
  · intro hu
    exact List.mem_map.mpr ⟨(i,u),List.mem_filter.mpr ⟨hu,by simp⟩,rfl⟩

theorem direct_nodup (i : ℕ) (hd : D.Nodup) : (direct D i).Nodup := by
  refine List.Nodup.map_on ?_ (hd.filter _)
  intro x hx y hy he
  have ex : x.1 = i := beq_iff_eq.mp (List.mem_filter.mp hx).2
  have ey : y.1 = i := beq_iff_eq.mp (List.mem_filter.mp hy).2
  exact Prod.ext (ex.trans ey.symm) he

private theorem oneSeats_pair {a b : ℕ} (ha : a ∈ s) (hb : b ∈ s) (hab : a < b) :
    [a,b] ∈ oneSeats s 2 := by
  simp [oneSeats,ha,hb,hab]

theorem oneSeats_cover {l : List ℕ} (hnd : l.Nodup) (hs : ∀ u ∈ l, u ∈ s)
    (hr : l.length = r) (hr2 : r ≤ 2) : ∃ t ∈ oneSeats s r, t.Perm l := by
  subst r
  match l with
  | [] => exact ⟨[],by simp [oneSeats],List.Perm.refl _⟩
  | [a] =>
    have ha := hs a List.mem_cons_self
    exact ⟨[a],by simp [oneSeats,ha],List.Perm.refl _⟩
  | [a,b] =>
    have ha := hs a List.mem_cons_self
    have hb := hs b (by simp)
    have hab : a ≠ b := by simpa using hnd
    rcases lt_or_gt_of_ne hab with hab|hba
    · exact ⟨[a,b],oneSeats_pair ha hb hab,List.Perm.refl _⟩
    · exact ⟨[b,a],oneSeats_pair hb ha hba,List.Perm.swap a b []⟩
  | _::_::_::_ => simp at hr2

theorem oneMask_cover {l : List ℕ} (hp : l.Perm (direct D i)) (hi : i < n)
    (hw : Within n T U) (fixed : r = c → ∀ x, U x → val x i = sums q h D i % 3) :
    Within n (oneMask n q h i r c T l) U := by
  intro x hx
  obtain ⟨hx',ht⟩ := hw x hx
  refine ⟨hx',?_⟩
  rw [oneMask]
  split
  · rename_i e
    rw [Nat.testBit_and,Bool.and_eq_true,(hp.map (column q h)).sum_eq]
    have he := fixed e x hx
    unfold sums at he
    rw [← he]
    exact ⟨ht,zerosAt_shift hi hx'⟩
  · exact ht

theorem one_cover (hnd : (direct D i).Nodup) (hs : ∀ u ∈ direct D i, u ∈ s)
    (hr : (direct D i).length = r) (hr2 : r ≤ 2) (hi : i < n)
    (hw : Within n T U) (he : ∃ x, U x)
    (fixed : r = c → ∀ x, U x → val x i = sums q h D i % 3) :
    ∃ l M, (l,M) ∈ one n q h s i r c T ∧ l.Perm (direct D i) ∧ Within n M U := by
  obtain ⟨l,hl,hp⟩ := oneSeats_cover hnd hs hr hr2
  let M := oneMask n q h i r c T l
  have hm : Within n M U := oneMask_cover hp hi hw fixed
  have hn : M ≠ 0 := by
    intro e
    obtain ⟨x,hx⟩ := he
    have hb := (hm x hx).2
    rw [e,Nat.zero_testBit] at hb
    contradiction
  refine ⟨l,M,?_,hp,hm⟩
  exact List.mem_filterMap.mpr ⟨l,hl,ite_eq_right hn⟩

private theorem direct_map (D : Links) (i : ℕ) :
    ((direct D i).map fun j => (i,j)) = D.filter (fun d => d.1 == i) := by
  rw [direct,List.map_map]
  calc
    _ = (D.filter (fun d => d.1 == i)).map id := by
      apply List.map_congr_left
      intro d hd
      have e : d.1 = i := beq_iff_eq.mp (List.mem_filter.mp hd).2
      exact Prod.ext e.symm rfl
    _ = _ := List.map_id _

/-- Collecting links by coordinate changes only the order. -/
theorem direct_perm (D : Links) (is : List ℕ) (hn : is.Nodup) (hd : ∀ d ∈ D, d.1 ∈ is) :
    (is.flatMap fun i => (direct D i).map fun j => (i,j)).Perm D := by
  induction is generalizing D with
  | nil =>
    have he : D = [] := List.eq_nil_iff_forall_not_mem.mpr (fun d h => by
      have := hd d h
      contradiction)
    simp [he]
  | cons i is ih =>
    obtain ⟨hi,hn⟩ := List.nodup_cons.mp hn
    let D' := D.filter fun d => !(d.1 == i)
    have hd' : ∀ d ∈ D', d.1 ∈ is := by
      intro d h
      obtain ⟨hm,hne⟩ := List.mem_filter.mp h
      exact (List.mem_cons.mp (hd d hm)).resolve_left (by simpa using hne)
    have he : (is.flatMap fun j => (direct D j).map fun k => (j,k)) =
        (is.flatMap fun j => (direct D' j).map fun k => (j,k)) := by
      apply List.flatMap_congr
      intro j hj
      have ne : j ≠ i := fun h => hi (h ▸ hj)
      rw [direct_map,direct_map]
      unfold D'
      rw [List.filter_filter]
      apply List.filter_congr
      intro d _
      by_cases e : d.1 = j
      · simp [e,ne]
      · simp [e]
    rw [List.flatMap_cons,direct_map,he]
    exact ((ih D' hn hd').append_left _).trans (List.filter_append_perm (fun d => d.1 == i) D)

end Chroma.Oct.Coarse
end

/- Scheme -/
section
namespace Chroma.Divide
open Finset

/-- Modes 0 and 1 use a boundary edge with exterior colour ∞ and 0,
respectively. Modes 2 and 3 prescribe the allowed single inner neighbour. -/
def RootSpec (R : Table) (r m : ℕ) (c : ℕ → Hue) : Prop :=
  match m with
  | 0 => (typed R r).card = 2 ∧ (c r = 1 ∨ c r = 2) ∧
      (insert topHue ((typed R r).image c)).card = 2
  | 1 => (typed R r).card = 2 ∧ (c r = 1 ∨ c r = 2) ∧
      (insert 0 ((typed R r).image c)).card = 2
  | 2 => (typed R r).card = 1 ∧ c r = 0 ∧
      ∀ i ∈ typed R r, c i = 1 ∨ c i = 2
  | 3 => (typed R r).card = 1 ∧ c r = 0 ∧
      ∀ i ∈ typed R r, c i = 1 ∨ c i = topHue
  | _ => False

def Profile (R : Table) (r m : ℕ) (v : ℕ → ℕ) : Prop :=
  ∃ c : ℕ → Hue, LegalOn R c ∧ RootSpec R r m c ∧
    ∀ i < R.length, i ≠ r → (typed R i).card ≠ 3 →
      c i = topHue ∧ (Short.innerSum R c i + v i) % 3 ≠ 0

end Chroma.Divide
end

/- ProfileLookup -/
section
namespace Chroma.Divide
open Oct

structure ProfileEntry where
  root : ℕ
  mode : ℕ
  mask : ℕ

def profileRows : ℕ → List ProfileEntry
  | 1 => [⟨9,0,0⟩,
      ⟨9,1,0⟩,
      ⟨8,0,2227754207823590775433243147310916468370374849062600436653936493026259396099582142389416508074723281040200605390602167861676369665500183089393258465787789044944580106941245628674391372988416⟩,
      ⟨8,1,33992831540273094316133645219357992149093962583112611752725588303416872550983513992921773841235563793704385471271864756159544476346205029418940618098725495553423075731117871421196337152⟩,
      ⟨15,2,0⟩,
      ⟨15,3,95146348133300077286688489415778442382491789253113792928219537798229498338479601877146385185281730153950642980896560192770849449644437087093889252889939651345247727791411604446352093755766167501186576086451312329228288⟩]
  | 2 => [⟨9,0,0⟩,
      ⟨9,1,0⟩,
      ⟨15,2,0⟩,
      ⟨15,3,712881346503468005386138036618708721774205569134562302959151109134189217519910804944221865685693634557384935003882366042191998919821750074174356174780398460587645071163961726419841537788608512⟩]
  | 3 => [⟨6,0,0⟩,
      ⟨6,1,0⟩,
      ⟨7,0,0⟩,
      ⟨7,1,0⟩,
      ⟨15,2,0⟩,
      ⟨15,3,172370709205107050852254386364880360210415717870374706155520987805095014419194579370550467436238144303494202135434013866566864479110943127772662897511443390115170045808502876571555690171818714680260938304486583047236⟩]
  | 4 => [⟨8,0,0⟩,
      ⟨8,1,0⟩]
  | 5 => [⟨12,0,0⟩,
      ⟨12,1,0⟩]
  | 6 => [⟨9,0,0⟩,
      ⟨9,1,0⟩,
      ⟨15,2,0⟩,
      ⟨15,3,0⟩]
  | 7 => [⟨14,2,0⟩,
      ⟨14,3,misses 7⟩,
      ⟨7,0,115818350919953051507918243765434350094579413008810675490235952072357200641590854038771022244706990439674709724447139138052193071122897019764052720515881799159410623465146131100876602728862809952518877770168586352198655⟩,
      ⟨7,1,1428548595173950775668518402258830956003715529445845244342018151832814983875399228750822524999277341369053216862567912410999386613717277114263543895566177911499811313312517218082760944503347426232529447259464536061641215⟩]
  | 8 => [⟨8,0,0⟩,
      ⟨8,1,0⟩]
  | 9 => [⟨8,0,0⟩,
      ⟨8,1,0⟩,
      ⟨9,0,6213535546169224797936916027069870702407560453008479021807797343545109559655077986991413710477034189104962435475372765992679849899881998771305058921250066779768541527661784650342611767344720146658833134675293937231⟩,
      ⟨9,1,22138113084795605772203012517577638576498831428901238727897344079786298371198641270730219457809864558424931058259758189415037840598118021249182170022257287806496704153776055188489017548656402888211426067944381954167369⟩]
  | 10 => [⟨13,2,0⟩,
      ⟨13,3,misses 10⟩]
  | 11 => [⟨10,2,0⟩,
      ⟨10,3,misses 11⟩,
      ⟨14,2,0⟩,
      ⟨14,3,182372730668284659273615177906335694686080038947408783933526678686681413028933956013940901627570712868081046889881400176815177673070815592914669111233176767417765859442317929975182654034292291330887103432197504250191952⟩]
  | 12 => [⟨4,0,0⟩,
      ⟨4,1,0⟩]
  | 13 => [⟨4,0,0⟩,
      ⟨4,1,0⟩]
  | 14 => [⟨8,0,0⟩,
      ⟨8,1,0⟩,
      ⟨9,0,336648697703994787774080694941276085249889718094240262634167954434534305620985456861032978694685546601006865614265932645187959540448996161555810851829129443347931534715071908306622007655690802834073559812169568847⟩,
      ⟨9,1,3288227044901027921213514305447892931675206314973436386093002392484753215588327269781463213555525110512800493779117051497058902713571071079925647921672502649434672193604558910508735326693537428665369515694264911⟩]
  | 15 => [⟨14,2,0⟩,
      ⟨14,3,misses 15⟩,
      ⟨6,0,657557119355196929307045640565029384468824699110221349648550279530150570700258165186852280030460349038082288708217661874662202988556757982403022182871368875254348681918182017231210546713233265861555275673108480⟩,
      ⟨6,1,0⟩,
      ⟨11,0,2572300765790655550422160354686739255358594584534161872788381211952149622944905007435089690779548788639041626452250460163630241724629478039027530286347161869083046807692164779431309024121243130980577268895563032897557071⟩,
      ⟨11,1,6585463665903316852320579434487515408383459643738284507231754254139829056776470383279547295867011946495571082440976389394581915946824729132577995141912439759146494467346106334880115874764287694795291185532670537⟩]
  | 16 => [⟨13,0,0⟩,
      ⟨13,1,0⟩,
      ⟨16,2,0⟩,
      ⟨16,3,18249762470489818261371479518180138491474917491910702914999033852060878465581649760373069551284767553249365896316143822502088435181664902373629416638143084836460090366348307810379556470556459008⟩]
  | 17 => [⟨8,0,0⟩,
      ⟨8,1,0⟩,
      ⟨16,2,0⟩,
      ⟨16,3,0⟩]
  | 18 => [⟨12,2,0⟩,
      ⟨12,3,misses 18⟩,
      ⟨4,0,706003508087530075889795730223290806472628433917913221654210253079256372310060900770492099712600474771960808803019605044187633509246282240056977385399674385684219648057644419294523279874546620530081533742763523899916288⟩,
      ⟨4,1,711519160726356033848850014280312317985613003883424737815370320435000997792804990196251575313809074040824067339189849497039562934961706101298001521225857725594228192542299592559936781140457522106766894576840987704819872⟩,
      ⟨6,0,31161127289504499327915799067894290172913729216289029124403568640543369226545884732156897144138194579406927171774859656317514986419711840445243231671797238073074156262277383936877066836741437125221225874944501781065⟩,
      ⟨6,1,1417879673863095791379922062798647538958844226130926674523294654660021543326989564688834187259898361923026796484092089888109513688679090644126513331971058340066057119623165968665468187748989702554457038593050223095054921⟩,
      ⟨9,0,612721670355804009364403736349366833675497949357019486039576969368904944657304610719413794568586403396012443702798388648262263014034414384864150556663520111657423448922625561020933637628520765724337429576713364307968⟩,
      ⟨9,1,706046588392867499120314518139800157604616732484835498889005985227959317836873042871616618105047011499974595154045469833091966841968961104653054903789670342119520966453208106637446542407922567995804832876876748220792832⟩,
      ⟨11,2,1196016433265952743395471289404697169072810493804166494441751843412187589432751524808206008010016844139447254468229251386542274918930189146569700041555659941780551561854379870201799604891256732254208⟩,
      ⟨11,3,35957960268676892038590389961822184018649431194204454606473697167550700673761468176778181148122561994408543826058708135701499335874521715632037566116234160675175150695749822189089609785629014385791181594296324⟩]
  | 19 => [⟨6,0,0⟩,
      ⟨6,1,0⟩]
  | 20 => [⟨13,2,0⟩,
      ⟨13,3,misses 20⟩]
  | 21 => [⟨6,0,0⟩,
      ⟨6,1,0⟩,
      ⟨13,2,0⟩,
      ⟨13,3,265568996408383549344794103276234313664796558863515961599722069100201779930426121369615426925189377395762985090421963341506932941184060794774731320559908293426822242359573830873120768⟩]
  | 22 => [⟨8,0,0⟩,
      ⟨8,1,0⟩]
  | 23 => [⟨8,0,0⟩,
      ⟨8,1,0⟩,
      ⟨15,2,0⟩,
      ⟨15,3,0⟩]
  | 24 => [⟨10,0,0⟩,
      ⟨10,1,0⟩]
  | 25 => [⟨11,2,0⟩,
      ⟨11,3,misses 25⟩,
      ⟨5,0,806861972681241343698904735622768342888739154389229897859359271720111537798678871930183659371873935162949924160440185637445552065319685775314358111153963843123698513314233952948579728495706077528074959919174779444433481⟩,
      ⟨5,1,2824013940920034706719703948167832729673584974620107066622504252662478217539566479946075407439061058612116906992594839814774908742293771840517276099569422234996364345199286379008953473140874998317631195765577269666681417⟩,
      ⟨8,0,2003739049350567548997704218331625494823867301376215537796829945848280527301575754099551626414727640844371150232171366474395008215846355752164705918937237321311080631082836818405022903374339074020697929905021112025088⟩,
      ⟨8,1,178510749636274191609989998884436679554364402428063863259506637950577901592516674794745855664808166204302765713876017729580991346933674365632249622968675912671151814346874121868833494536520635872130511237274918279184384⟩,
      ⟨12,2,176501051274157949136730215837915640157432746835531994245178529715902571424606377775586590692621482535123166040801690632377820070909359842044789356189931486591427068349949875599573824562850992365845647745287773705207808⟩,
      ⟨12,3,2674411525046508105409967680267910569355722573973004338482502365823507962425480320438808839192434428801983397452481811461034018520820253873981382025010277921851807274769979794122673892661705147125158133588969258630742464⟩,
      ⟨14,2,14134776518227074636666380005943348126619871175004951664972849610340958207⟩,
      ⟨14,3,11488493723905625434561669916840233331306933306010585408669096342770686814945399283436129820181171960610721218449386229178984508231644349700859147175199732881297625966359247719818927584284447347538728583167⟩]
  | 26 => [⟨7,0,0⟩,
      ⟨7,1,0⟩]
  | 27 => [⟨10,0,0⟩,
      ⟨10,1,0⟩,
      ⟨13,2,0⟩,
      ⟨13,3,1610570471346052329471943906482628457830453403351681903956109329873240865521580458116542651728627350079135694865465093615639710150714604737210520817013289994149531114102949845253331506772406720710952547313513830385975296⟩]
  | 28 => [⟨6,0,0⟩,
      ⟨6,1,0⟩]
  | 29 => [⟨8,0,0⟩,
      ⟨8,1,0⟩]
  | 30 => [⟨13,2,0⟩,
      ⟨13,3,misses 30⟩,
      ⟨5,0,806673766651382251261930808908564082934314599809099543989326275731717397868757072641649409621505662007965290643142106186443052488153980600921821814051437632645300617616661028842694950889839065856931479512663138236366921⟩,
      ⟨5,1,403341502875340639525546531744573358955537187901691121522239002407052453015674107047991395380026981689486762741287953298134293032943111234139279813755008245293749896981042847274499544320147752358738498309318378621239296⟩,
      ⟨11,2,3774883802394552890436592834238643155427207069507205318136429484409405340454430911622637715008882879009142776137371473182819349884304167277488072962863786095165323350015⟩,
      ⟨11,3,1887441901183331899430377089637333119420397596903383119637068690775518002210355767540383647443057124766929398513660011581873875334271981237376296646204063986567405109833⟩]
  | 31 => [⟨13,2,0⟩,
      ⟨13,3,misses 31⟩]
  | 32 => [⟨8,0,0⟩,
      ⟨8,1,0⟩,
      ⟨15,2,0⟩,
      ⟨15,3,0⟩]
  | 33 => [⟨8,0,0⟩,
      ⟨8,1,0⟩,
      ⟨16,2,0⟩,
      ⟨16,3,635258035824623586579905561859362157297202760429932257746649839904445677746057747152781495809292426808574361912586704564543641676609025075146155611570741939377965575641926900715994214301696⟩]
  | 34 => [⟨10,0,0⟩,
      ⟨10,1,0⟩]
  | 35 => [⟨8,2,0⟩,
      ⟨8,3,misses 35⟩,
      ⟨3,0,18446503846074940414642416885450063497277313718474316700112994038594434683746845356441387180382301785171193765603277469326866037588405264618043827413311592228465137715304433921375529044511523149979358789216763904⟩,
      ⟨3,1,1196716945792910605443506870359115943493234469694365405705747505501064312122386221769015512859288128506388168761463590720408094063430320631737534111101473322718285951229898360593680007825105494784207306609519493120⟩,
      ⟨9,2,156764264773050159871049301708892816983761437470339811774904666749482233120354182345410170626020158859635013911473381292658258779571107924781839438342114570441401998847475566201339580383308696712902606847⟩,
      ⟨9,3,156764264809834837624695454952639087866450154880228806664268716989817328797320535231916478887562607678224904345199726810001899534504332404945941891454179208514507402929849885892587321459210416447733891071⟩,
      ⟨10,2,156764264773050159871049301708892816983761437470339811774904666749482233120354182345410170626020158859635013911473381292658258779571107924781839438342114570441401998847475566201339580383308696712902606847⟩,
      ⟨10,3,156764264782246329309460840019829625766083747010010140532122007079614656833932528106887942477794808037831563761789157001034599430443207784537531629652369424958558660506708546012846181680208085717614591999⟩,
      ⟨12,2,357689246321745913277446273792696038748473590799086157552935523938074853982489030983930671406753713284115687155000971637957280902252652615642451482172007115658726595587081136134964968720014051771635456622628700432⟩,
      ⟨12,3,2824013958708217496949108842204627863351353911851577524683401930862693830161406617991267798164378453621758142534026277023422619588637500715113706555183441958060626054792232904182361401858159625860237274264008113396908304⟩,
      ⟨13,2,357689246321745913277446273792696038748473590799086157552935523938074853982489030983930671406753713284115687155000971637957280902252652615642451482172007115658726595587081136134964968720014051771635456622628700432⟩,
      ⟨13,3,2824013958708217496949108842204627863351353911851577524683401930862693830161406617991267798164378453621758142534026277023422619588637500715113706555183441958060626054792232904182361401858159625860237274264008113396908304⟩]
  | 36 => [⟨10,2,0⟩,
      ⟨10,3,misses 36⟩]
  | 37 => [⟨10,0,0⟩,
      ⟨10,1,0⟩]
  | 38 => [⟨6,0,0⟩,
      ⟨6,1,0⟩]
  | 39 => [⟨10,0,0⟩,
      ⟨10,1,0⟩]
  | 40 => [⟨15,2,0⟩,
      ⟨15,3,misses 40⟩]
  | 41 => [⟨8,0,0⟩,
      ⟨8,1,0⟩]
  | 42 => [⟨15,2,0⟩,
      ⟨15,3,misses 42⟩]
  | 43 => [⟨16,2,0⟩,
      ⟨16,3,misses 43⟩]
  | 44 => [⟨13,0,0⟩,
      ⟨13,1,0⟩,
      ⟨17,2,0⟩,
      ⟨17,3,5515655268893954966452284216116768879634175591149855690125137731429529908718316736456539271613086658638244142615824657827760937727780268739392628182296543225104180506556462059911299343209096174493150164610632480980992⟩]
  | 45 => [⟨12,2,0⟩,
      ⟨12,3,misses 45⟩,
      ⟨4,0,102737169252070406915075026626668633678847882596396743510369473981224944550805791063785414825691150705930801089175955206396607169997561478413662685732818359004493505050806338699441332938697560634470117979492937⟩,
      ⟨4,1,5265272753014729340744155184005281113385045835606030120088215188002162782420383070903584804853146620560969528699535279905571533819188707807404948131213278473411807912440302860921725799154515668952152392690078281⟩,
      ⟨7,0,10521556016269534867530629057490313841253401098324209619742254083159478981003884635397526627091317140839694162018568629613373209662270229138245219053321321090892965064303899787082353258912169847637204104827408969⟩,
      ⟨7,1,10521556016269534867530629057490313841253884165512786991840167787386250746952938322183207406001501376597612065715734242522485003189519823254646330918897023243822494185324549771989626435502665391373676730170474495⟩,
      ⟨9,0,5504900504224410692433594934999161408442893514029804640796910566632130934477647260304494440806583693998603060054640115162638149235512761214754180289381574050317523793889477506820937049048864902221680812230954394320896⟩,
      ⟨9,1,178505286408999081916595343482770899802185349309789836646727400047485095100292226724961796032334939928301594431542431954485531414619666296628579941842883237567211549010851504458212280181825312527583188025673113948651520⟩,
      ⟨13,2,1412006979354108748474554567242989964886617553025816772171198187876718445179607108675309508862615418782030015025445599329926492840120449943091849841015577584614574969589755712954383963692138726691547757453980471293648896⟩,
      ⟨13,3,2475847854209944106914287204285003553024741264470435371323555906152520890343420915053023626845117278969480076194766112519547476628781154176504521690848878794378927739215071818782375070588493506075962459683088556737406400⟩]
  | 46 => [⟨6,0,0⟩,
      ⟨6,1,0⟩,
      ⟨12,0,52871844448711479035657103028010438759663382117480398848⟩,
      ⟨12,1,0⟩]
  | 47 => [⟨10,0,0⟩,
      ⟨10,1,0⟩]
  | 48 => [⟨7,0,0⟩,
      ⟨7,1,0⟩,
      ⟨14,2,0⟩,
      ⟨14,3,88253150444895415462363053580133013264579017560166081990006069392987276729562187727748778887949038979239789830738400132730263058317791555615461865421508794459647722594314171962588630396914084708794680313946565819500546⟩]
  | 49 => [⟨8,0,0⟩,
      ⟨8,1,0⟩]
  | 50 => [⟨6,0,0⟩,
      ⟨6,1,0⟩]
  | 51 => [⟨5,0,0⟩,
      ⟨5,1,0⟩,
      ⟨11,2,10273702932711667006330058365000251299903007427389014876731409954110974979811885521387368752884571189272585120117296688414225342191196306720800258907432668934342100319236023752105450828627794953875410418401280⟩,
      ⟨11,3,12544222811623107062003049553673921923307704691338494430176520317293176972671194403587436442737489135791335990608779328816027485979057162056071132579134299347500140850513144523589745987461736393163224907776⟩,
      ⟨12,2,0⟩,
      ⟨12,3,8781210061827421868656387763453831783137120244650140822874124988223721030797171110385241811219177668787792543257847493311931447657982598408965555375636793962781930726084144332694296343278771104335882355136⟩,
      ⟨13,2,0⟩,
      ⟨13,3,20999448794463244201170482848318693960528963577325769649013437901530491126449775461653038941050485368089738698153326320461080320036002958083470518085919233972832500751307913983880739193492592231226892050069716992⟩]
  | 52 => [⟨6,0,0⟩,
      ⟨6,1,0⟩,
      ⟨13,2,0⟩,
      ⟨13,3,0⟩]
  | 53 => [⟨16,2,0⟩,
      ⟨16,3,misses 53⟩]
  | 54 => [⟨10,0,0⟩,
      ⟨10,1,0⟩]
  | 55 => [⟨14,0,0⟩,
      ⟨14,1,0⟩]
  | 56 => [⟨13,2,0⟩,
      ⟨13,3,misses 56⟩,
      ⟨1,0,5504890066102139208278823402829604133840838264047107454732333660644317049766580445891001593476848946882047321444404704769745530992769384194214181883064743141349460712101131198908016133523716581702348170449410488008704⟩,
      ⟨1,1,561862758154372081413658815242894537561597087034173187770898023658644330863976237909576881114152973728295470205248550290911218952150187374057028969908274138693333005816497374715582340617031465771658968563712⟩,
      ⟨6,0,2846743468830610748890831976589206881757953126415423147311554168336659203853586209200111141873941543382967583685843974116234967110614634848642000352476133304093675143661186937474143739985120487083597848055771717173248⟩,
      ⟨6,1,5515652551328610209398015300790259398675594875990220094898415243788775324375913348292118269482966647356513281360110473828462236763228873550706879504257395729091799207469566940888816816001261373474137075725972216479744⟩,
      ⟨8,2,10751717862871415941509683131249606381521733332260619456871135857268962298210969058147599039794218303608500308380450536548134246815726940259070015603950955453046353577032845576446209590807416241424204797431001383423⟩,
      ⟨8,3,10751717862872029497939948565006968258293197943799020531245717857278186600546270312178224707413978057584548717734541404710929478508550038255188707903680517936372240193568493756389809652411389445057015232327430701567⟩,
      ⟨9,2,18687756769780511615554485744282733580249704313913432735988176257459510788075938191205670279196217890536711580760935388918680056551760447494472354414460969477053311693734496242126321392131262906368⟩,
      ⟨9,3,5016456528800875703684388483324913648159284075361344751641448706862634840307251390623672393127933708393115817856336788288076925191049941176020920331215553735984794001057443519047819592890951395569372758032⟩,
      ⟨11,2,5515652263101987298738074367036112862513499552984870413299776904846711440354499469316934122052004202908258685643432101774465258721399269222455991372678829028245539125339565948150418840161478155043055222323238525730816⟩,
      ⟨11,3,2824013958708217496949107676501050060880475549036097749272591884372843642431840636315718779566236235991457635873053489308631774635684433878643739511328138445080847566588461802219488351295837827854962206259527139412934656⟩,
      ⟨12,2,5515652263101987298738074367036112862513499552984870413299776904846711440354499469316934122052004202908258685643432101774465258721399269222455991372678829028245539125339565948150418840161478155043055222323238525730816⟩,
      ⟨12,3,2824013958708217496949107676501050060880475549036097749272591884372843642431840636315718779566236235991457635873053489308631774635684433878643739511328138445080847566588461802219488351295837827854962206259527139412934656⟩]
  | 57 => [⟨12,2,0⟩,
      ⟨12,3,misses 57⟩]
  | 59 => [⟨11,2,0⟩,
      ⟨11,3,misses 59⟩]
  | 60 => [⟨10,0,0⟩,
      ⟨10,1,0⟩]
  | 61 => [⟨13,2,0⟩,
      ⟨13,3,misses 61⟩,
      ⟨2,0,5504879516494058724719929739053285237016368129775169476575224192214993651854978546647484725607261215599345533970542458750363595608987000778707866625662746052966178567595212072246501589180466476457957795601598000398336⟩,
      ⟨2,1,5504879516895375248518436320027179103536187882270588733715918946497508714411145106633175619820000316277061967708542942053650187787335057802332573575733568717350455889475677923624157905185238427615801793059156863746048⟩,
      ⟨9,2,10751717862871415941509683131249606381521733332260619456871135857268962298210969058147599039794218303608500308380450536548134246815726940259070015603950955453046353577032845576446209590807416241424204797431001383423⟩,
      ⟨9,3,10751717862871415941546253946505024612591166148325297576804831568178132905924906867307844248483662844959874102093468090599722692896010899185501044382299608434399330206856200776921193036745345136455228535807076729343⟩,
      ⟨10,2,10751717862871415941509683131249606381521733332260619456871135857268962298210969058147599039794218303608500308380450536548134246815726940259070015603950955453046353577032845576446209590807416241424204797431001383423⟩,
      ⟨10,3,10751717862871415941518825835063460939289091777809462797888083881836548535102288440035921934648938622497087937787380413822036434789198428669488540997065318202456579555074791642085280767920764015311613773863026950655⟩,
      ⟨11,2,483067190377157293086918786574591197813863107791081668069510838521158762262217190655713366117269370944244579910915811775010918979511320792228338885469377085883904398721023⟩,
      ⟨11,3,483067190377157293086918786574591197813863107791081668069510838521158762262217190655713366117269372766548258313305081011489507761774082979129224679615823540509048943149055⟩,
      ⟨12,2,483067190377157293086918786574591197813863107791081668069510838521158762262217190655713366117269370944244579910915811775010918979511320792228338885469377085883904398721023⟩,
      ⟨12,3,66360236012195939164057777257530747379151019806226973443723822369439817587288370381747551618476602935727349837657510255993816620896106520236230039597050388001116574039641702064236850354499586628005034130833489856036863⟩]
  | 62 => [⟨10,0,0⟩,
      ⟨10,1,0⟩]
  | 63 => [⟨11,2,0⟩,
      ⟨11,3,misses 63⟩]
  | 64 => [⟨12,2,0⟩,
      ⟨12,3,misses 64⟩,
      ⟨1,0,7081949299971637420005650023705071453575204767945603526025662096529337319827422223422520222782234523692800614112381739799409855558012935635607609852345493219046826401813586896669588930733445560110386370225029718724610471600599621338922777364802228997715709848575564659714264771102719145578562827718647952378389233467399615998846833333605107623636859935012081506372109509072403568985913537155235125767380133141544110995477586203030977073414360059594601112429670712914685655425106668485512330961335523139080616554275918380335473225572399890655220804131547637782839696588027771339200253182292596489542233278495250814801657523100276834516298584481304461787005439⟩,
      ⟨1,1,7051852615582697953091301617560822170159580942183114501704715110647107052739176314998993118487661321065853581042562736809311793998132183716321483665574573153946920541710914370392984763874340005856241297412776093905691354654464890278920392346702450861549205362562653063628242599577509235372823415070766810506629700518185816838588156550562164913800696258362200870596474478868011864909250424352463368263206699633546066109720996826731657387191527718757861411837921560368179180759250706945575424646717579191626101611050920823409283803851248983518292866981980123440734245475017543119288717793784322176476216750662148531176638084849331715949063734337664314664550400⟩,
      ⟨13,2,0⟩,
      ⟨13,3,5982320434099703726674155144259090617928523829091220799791741940095766066022297882144708117774823875189688474341484871337104740837183347766070231162409614852655148913060320535845854380923030602544701110487379352132581034204441427427626646590623956931001063101013581351872240529968381534973005266479468433266449993306552401704998115410844170565793095304082544536605297125013740134679499834983897927394772275345757922391379719947609030009013757669955577359489725087679365542088000694578201861723959687890009823922667370940776470061950535492814759944482136401847608722224492414787821093033434225069750943758846188790924327645811951265163925037373323831511418914⟩]
  | 65 => [⟨11,2,0⟩,
      ⟨11,3,misses 65⟩,
      ⟨2,0,353692548666184711770024879320642070318559460553891621486975351326739774638276368267440336934696709131129541696447657450040902624303611823816978554214446227814063038301349542677550282644245498994994631051315059368132608⟩,
      ⟨2,1,5386543864112731569515746021369649146396409176902811874778409079932853054495524775012448093038239105596330673295936586684769909458353090456381980879259648295029273543006866304940248860658167297363793418323836796928⟩,
      ⟨4,0,99271325707765293521056980416556779862235604137286242316864507467200185626911197035222486726473574469495372777642178787068991854382710572527845738496311381628084653857687237763327328260349294302218129265477844692500993⟩,
      ⟨4,1,71692959189537286868727207246706812807631022914778713610203258183862562111798645805645043720170663137830064580671437157725666128935502419335975871898645392276195855765728670727920844039709293304284900358740916844888064⟩,
      ⟨13,2,0⟩,
      ⟨13,3,3145645454737237121173117420820014699706711104862893647314180445958007663103748134932535221418978085293568740213404481220838368387276827974933708530485079321122560461912708221730779409584123598574758093417289544106240⟩]
  | 66 => [⟨1,0,0⟩,
      ⟨1,1,0⟩]
  | 67 => [⟨14,2,0⟩,
      ⟨14,3,misses 67⟩]
  | 68 => [⟨10,0,0⟩,
      ⟨10,1,0⟩]
  | 69 => [⟨15,2,0⟩,
      ⟨15,3,misses 69⟩]
  | 70 => [⟨13,2,0⟩,
      ⟨13,3,misses 70⟩,
      ⟨4,0,1496267037519526593867159503281581915442992247686922749364610889447471760330876409004555056269987869994589653060336134485638094121891736494808035460318946676919476891442761935602000305474249504559715869775083664138606194612879954167363460236502099878178171083733334966471089515056252964868088445736869491742187072326010347831733852805923968715700722385034226149905392538961350959848924445456670632026023499480263662863853539933090513169973271096356014814564297340810422552159104708616151319180909263412003448209731862404857271801414637044378744776309035712127650680763137180841008381924939661451017550631800404803216825889386481326389452032422206154483957759⟩,
      ⟨4,1,5806463884074067983460772733215289936256879873716893552467468028986611806788210464226494978880867780214535315128115701791387767420693256314563374474909038810750944604460656224867242965299699212710547984596782341793287589811765717383961801805007260700709501445908402359741586116157739950242524298826611696788659479484851687377900288555184465396957774056767102236465590170339566706675828928607957655012321788569872018952247586877373827387664844238375749786872520348983420120508202247657083099284307809762859999886828924093679008481542387051150494603828864790010342820635605173052675643594623399043748829096417326756187865658041627036972993045033288961762525183⟩,
      ⟨14,2,0⟩,
      ⟨14,3,2468127801286554599015574854663414599101590665667016678053214714973812298665718094880742114616733508506111965524839909840700299023139111057040726326194393779948712683195435376638919982606830623466995453142398537837849316005182448322940721562048547572229756456807262956722525679571521303940956202021751902038778400621219157944350371487862113430956978876449861813341343144627875001246919452816416069909574340934097467553224233333073824340056277097038226541861464043964853741210140161670336115139167729848694790549089582908461027901785972318000321276451445283658138895843890522311186619891710303519333966083803447569105944267465791489978668981157687004238152128⟩]
  | 71 => [⟨9,2,0⟩,
      ⟨9,3,misses 71⟩,
      ⟨8,0,167799487851115478650051748158995747930067676208468249196518210023826341410336165577244099428929652204257003145920080661970155557256573747957458197479181078303749664427721132140840395738139955900068078747273723986929050189155627139495821275283318388950618719598218199428094097833273605483576436737657285335266795747472513330116769990031628472218713917068429516923069222355655741351710539861853586878175806848181438046632066713678562943463739570759079447901406905875274693270338934056605349832628091209667633260376569983835754482342301879507050387871561488692968504600768185193962193061249120002663813359770274943485990687360206181756004099613788209152⟩,
      ⟨8,1,167799487851115477340165415052440076845766290024387897162902997355810623148263978950900167672288630811660177754840837930742049871202948817262931955359489977183451919794026791666828033855844316487583696137433773029775899227959624090813872678864306210665004230653807763414315214691070812322053846881610756414680688411165591966415462734730129164214786782876138771653673817129490727654417382670518620672038782773928286151845930134102145649973430852855544434227402693925507583802038689390388215854812225921614040986249403754926645525396258828116984680201636755734257562744465184271413542361758402308529598432075079660540565271881247316141912339708261695488⟩,
      ⟨11,2,21993814635488096402956621924816407663635602438695511712983258701911279156476262100187940008106026338840572635741604058383441031135943146464708990537851227868071334770340048836850556892686753135565301586066602043043886326109535366690261423852393600872887796274942458370909038192639720767344075118306614438693316631931439404942370683082763475668442977742456789403522701381685318836421491269341049320753682264249230233263723093612232866279880960959620006963426600109984707822982976948026779680955227322435721091353485349309854877702546388069023344851479357751835128364491973309559053860394751450799361970591806358123388607746025683523412282324949375209439232⟩,
      ⟨11,3,22521666186739810716017129863546474247925813985186306383480395759255528225307602622048657832655190220329482238682461950972718168973526676399358187928861346776521219674449487413143938633116385284968079438670499491674942245818135112916568838094066910812555700331112893305476846644429835038512494730822551498308635019883138935650320696253119637245688615307837663008892631412200451376931846625053849865738704241606298457660996449776528735990056053046338647466055401021416924320225756432816695948370484951785090923417310738147556890228370033660941750399210400777401338572483704397510490040502818809852400993191927286678281355489128348735078697319599008038405537792⟩,
      ⟨13,2,0⟩,
      ⟨13,3,827412359693316919854193763239093537778104629192056214078576781406386792088571921298027960104206749646637254360614886878406233778892166201472024608567832771957274038283392530470880236132640812535455657378393600197437001916180428295491369167354368791570614502079734081002431666015866612243727222913430039239541773695942875016362700744881860655897859802051279122491436908191227542715334243921358451711730547363344617455792399720112192872760988661609486329209261665315006341597938534244235674519510601143902585017657600027129052963006021240041967325305072736627896763541301980735471616⟩]
  | 72 => [⟨14,2,0⟩,
      ⟨14,3,misses 72⟩,
      ⟨1,0,6026242118498398850753982784522050116012091876994953634612845270749511844758978278384274845977652135916782002064276828389078765753113199840804982801650624083303869648611576220636022250708019963451608890163009731818561387838481995349172125864884994840901233949906251105483176277140860706760215281980382268965458793130239378739361059858412523837003869470439238854603103132704305148949026121194133037399926892420880743456752833882514750666765816306850888034140572269250781875909349921429037586454338242098927260839835883689623678699441734257088076816148590324338976450477395222971146268157070176057457258777263035895190374403387308402206743348561763101145301503⟩,
      ⟨1,1,4266730235352052465772155756909176499391939238059624880125886594752316348088692640413068611959367883434656568120125067125485076928360638856507301667740063907668910878286434815729448685382582921455441880601008592400167040681589235069819853009504840433745059140554970775842534337765545658488878763039932102218652865773372298152005013088188050179271707023222041070804308083547527204500096614101182462614906576582357633739823992433274188991982818103895949313552343144168837547255931194475573170229607265614261771710011252952660409096388914479417334680494471325845334537991849263580582165551049265882451915780273624929518758992659375354764701699356085002197533183⟩,
      ⟨13,2,0⟩,
      ⟨13,3,6434761719697234925657099568653053230491023771599948112929366261190711957168699771612069090269642183754974834260537556105410974355885461057737729458473007908506625380195610371645429196998760648806296187346599689351548741006570688953547969358537128492891313034042932500932995947303528591563133966645947707309567536738941581147545263778451930883877799354096135956279363465332803766187158882833087475106109352016269399881568684707935997892231419069918495398932582170378200225181024769122850027965809853066072843623712547323524369144813937477959314920045383777856296086530345044747207406491245536566882923823503103169349811236718967034567675266987470518876260644⟩]
  | 73 => [⟨14,2,0⟩,
      ⟨14,3,misses 73⟩,
      ⟨10,0,2490465269276047250485411682960540453344904532499690654985311901449766318735090343379946685525364635105325953567766123913020838611258021961895531270597446564060706481232218247368323349104436679830357864461151085926560235246325827362080836301371422323205528198549073014291245179100527289291378921665802555861111000604559894555418602887788249746591169679276237716312832518386276260343929630914139342556453289577291313987961563528655859876957937225422711712760328619097642551014926429883965109572368972303764637663895920252912088177867408307508911620438900226162253532327923447818047259232985380589451850411287957969916837615916780570906140010570240997908549127⟩,
      ⟨10,1,2468171514364399159962310109982950246727708009819776131127822081196218331810891527744619312831819653897513638863421606467347337223788571990096840721730960490315150494467842929533290616684850259262407087551167088043856834776212420401564191007729893832598508412792411031214083264078288733488930354115703619243240322066712385930964727718162385973116641310519510657448569595530255129930002889669912026414075069561486470991081011444586622832241100841335686103607525804992132431459798736044565135969645669766759766345782097058234112586826292274289168578154718273394610979108573549233588240138333108650734294664364856130957535547332617372412156642665955665693642247⟩,
      ⟨12,2,0⟩,
      ⟨12,3,8166349866109478399264413342215839570208579932574553794668785526207108270794640708665047856209623239952448815752203638077650332086071102770731724158136888303926330064176671594258371444756778737488276562304878572070708122963933417445470396872447207882951681893006185439657426222007988205813248894679400489987833387717552887426792553217817714140773106894621416653854314264809230931807188271287660635323310480431364996451189376084931153246689468816503424763693965474213919224530682632356504568774262576755365921219147245621363466745057159927907110248386275567265455684478177351472428746093349021466614620496273996965459540739908240932864⟩]
  | 74 => [⟨12,2,0⟩,
      ⟨12,3,misses 74⟩,
      ⟨1,0,8270501301079212038268988897674119451485074152339141906714106741285485965388784235750620354949071493496386880175974817321675150624566553034275287812499324339282736331838322126247358218429673514846286763788684094749933387403129192279473508707279902742640658556363530840355311069604715283023323528011552743199616927987942060900243416353733433456196270155602937833484685622763561450734305586654838819966093414187469143453264117744581876051054661462773721458814783398793708445201593848313727646451603809400027672176222824408114831086977985913643429025903398574190871623391178908574100565213916317714572181743212818369062018729926924018988366196192488145813504⟩,
      ⟨1,1,16108751113752696318251986070704996522403387842580359182012628649900065833280522265757911251450914828071706970156525979455698700308466121910967105400878103616793911555403239622441759926567173283746843080777516405774175053764761092627212733212894524801758056139418256090900268194325961017690587628517882260811242855660253196297383354448425242217343424902619718920186442550787767465311955823237815899236414179393050452708163258111846091993480550589289493841872303076115667554259940653716402030399291440769642756649208206006245057633688606734084225258994025894886033584878554970378707916890929491806984554391809747727726116592001612124542831622620343959552⟩,
      ⟨6,0,2992017976247932710685137369678417631556242153888114155470941997782886645463106805321139106804893255034255142611016208581743354365399735482882902885706640861533088308675422793564962621081897129869045291338487507947299256149646854175418169897805662442358504673815857370401747089200993924751485804249511255631004009577970573978836482458375084959249372070119565668188469983808607105500875048158149614279738675476646762221770883245228671528249073603455062442448942707001321189242640383802280838250054099017830807079444707791856343368986609061888894544052981809808856729311848260476865191481936448789602389175953424072160630939442343623169884918438734394617233408⟩,
      ⟨6,1,22521666071377674851585153770328208158596864333523410153204107424876952106834021826162190736795954270641087070427687569033427156351722563913033367798167886506362063258060609254409854301916393087062629061149454341506372147583199106169135560698204132278449603280814521129556285345332113709235245379521993616349268220709363232386468536036954520163862668670449633999715301238614003194889078972168029865167299448990552777504189449736725517517685625558948375676107306652906646306036451990008731122147682831272085861362988652188727116897642151698335906201749896641321846950144778087352310291292696934133567325753842468086315932495473725581701384645424774128718577664⟩,
      ⟨13,2,0⟩,
      ⟨13,3,2749903277528822625797359249675325686576973246886920568901548337453521985201508955321098163913042363909694884255545246186217875139455609109484430377610262186550435698212642784071126399832652716208668935685376640259282734871363770263109736162721721450293826702680339657149246313927718826905309813531423991908529528037215478919953288792680871384777461740524503678669180585628939295595036907898897437341435254220773210760890432375494133949446832719298747568521042292363815064741258287312201095348134019189778067233483036149894837924154582779808526826914392561572711407873295723151492794296665572845826350507829705988923057166120303901496796776533644191727680⟩]
  | 75 => [⟨15,0,0⟩,
      ⟨15,1,0⟩]
  | 76 => [⟨13,0,0⟩,
      ⟨13,1,0⟩]
  | 77 => [⟨14,2,0⟩,
      ⟨14,3,misses 77⟩]
  | 78 => [⟨12,2,0⟩,
      ⟨12,3,misses 78⟩,
      ⟨1,0,52437352846962100314763284835808623495216804972142078974024540494001508106301222563225643972599605597421819605890943680557778960838589010947366375418795984217708921193809418516747435068574071697995004232526342432083462968239188177410290133234904384754645314059497469677301434343844825137864692773147537138139985279830623204106076988904956345722268072557218932920468338864056446383223707668020122498081856334216879669816813666586076969715460691164570345730436116582064445298970971774118401495025162956243363065576269001340118664223887527503455481517363686134154156439565323824399387328652497623453029145215598615716169884862593937674888094780308329472⟩,
      ⟨1,1,383944384133986891877616239269296955940825699624946921490563983625037204714799053294016817393809886641818454745015318594881172555074317714076681019374246753181185842376707088582302574116024981181251301156156816685170034961849011391994627328234159193055776115613135558883532779050174670813674713520703419642490581409983640161915609846462048983825025773516359583997591892723751901382753298668593509390529477899272268101639365239456887853867477713449727392796742944720281618954303276136376982445862436217006039621929754945368277531933840988254085817224222814287949496016355239938888312906969705630878146837141013337963795987308193203680706560⟩,
      ⟨8,0,43901800815183530838722372608101469623932938007881382488760613072708181985411805691142201684470117234237647480153492458897894605498706148647356201411344510153328045582836278659287618990657924619698766820691769447926222675726276471517713527612186082653007411171662422155123246044776660125368292542853225373208609480067698709963232991355130516326009589052671856391833025817171003531899678761481577596293299902103518469376437751049494149923411821655061990387607943630461088849895430215527088056965489401327909778097802313913207402981112210952338181462058899251771483425485777088440806581214014096736142223273289745293614436326897719259076439594221155456647679⟩,
      ⟨8,1,881556597727491307344649729792635114968958113584496025502045023182151084978180487471812394424240992990898740960470360991968482467422780393132326360946887077635314507759119925497949239484594825882794296255804697710719184377739935273393358541513608386429692077612476915998622276973624087016617633540492702579583389696675272015616391601891450143922698966205688622914206032894346952315846392363418706607695440598822905431474365807444653072686689054596327899252382829971286766706867790619673333027182665816476513876131974970517714213664213448201387623424557586506913448906811632017406932726888997725611254741472957858818857273886511246934883173713903927351574528⟩,
      ⟨13,2,42956669529989816796800125850080454401554902410893906338448716899330289542467631049685428810095132449853116474215340697693153033862977826273188637260971675550135497823435183251215130954224181223470409565268788747230347551975886428838516837911617434857867465227536107715096893318605454640958509276805788064977333421243498368232897540431263195885074938950623646781700076775122431883072832116540022463345165587655440587999909543033398402386340615408991635618564242703064959381894095132026933443561629397530236830383801698976659480250036120691495788630395009767829664619116353880715046632270651718193224381080278315834288866486791114263075815089454125678593⟩,
      ⟨13,3,11634942725519582739047593329470530778977160699679003995971274891488042786464381916301977622901347138326434182155063212900650923833561145915200479446800926779313322337204608270074439322652490695100260774423024323643538175701241837711524223218102403685679487444849446218542768503908816991805236587331490391368335323798932778722084422010080865030317263753676829505318263603279875438910299008891124506765466264525989990718065333846572601756900962656896576078243496757627540273466624417439733303453970583519441164706048777104771759602279217760162446753916550633111526562905946431941544603631507581255536563825973074300322559754484666937857761080059733500225388577⟩]
  | 79 => [⟨14,2,0⟩,
      ⟨14,3,misses 79⟩]
  | 80 => [⟨13,2,0⟩,
      ⟨13,3,misses 80⟩]
  | 81 => [⟨15,2,0⟩,
      ⟨15,3,misses 81⟩]
  | 82 => [⟨14,2,0⟩,
      ⟨14,3,misses 82⟩]
  | _ => []

private def seekProfile (r m : ℕ) : List ProfileEntry → Option ℕ
  | [] => none
  | x::xs => if r = x.root ∧ m = x.mode then some x.mask else seekProfile r m xs

/-- Modes 0 through 3 are Y, Z, T, H. Each bit uses Oct.encode
on the vector of exterior sums at Oct.slots, in increasing vertex order.
No entry means the indicated root and mode are unavailable. -/
def profileMask (k r m : ℕ) : Option ℕ :=
  seekProfile r m (profileRows k)

theorem profileMask_mem {k r m a : ℕ} (ha : profileMask k r m = some a) :
    (⟨r,m,a⟩ : ProfileEntry) ∈ profileRows k := by
  unfold profileMask at ha
  generalize profileRows k = rows at *
  induction rows with
  | nil => simp [seekProfile] at ha
  | cons x xs ih =>
    rw [seekProfile] at ha
    split at ha
    · next h =>
      obtain ⟨rfl,rfl⟩ := h
      have he := Option.some.inj ha
      rw [← he]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih ha)

end Chroma.Divide
end

/- ProfileCore -/
section
namespace Chroma.Divide

open Finset Oct PortAtlas

namespace ProfileEntry

private instance decRootSpec (R : Table) (r m : ℕ) (c : ℕ → Hue) :
    Decidable (RootSpec R r m c) := by
  match m with
  | 0 | 1 | 2 | 3 | _+4 => simp only [RootSpec]; infer_instance

private theorem encode_project (p : List ℕ) (v : ℕ → ℕ) :
    encode (p.map v) = project v p := by
  induction p with
  | nil => rfl
  | cons i p ih => rw [List.map_cons,encode,project,ih]

/-- Check a family of words, each valid for an entire Cartesian product
of allowed exterior sums. The exceptional set closes any remaining gap. -/
def checkWords (x : ProfileEntry) (R : Table) (ws : List ℕ) : Bool :=
  let p := slots R x.root
  Short.checksTable R &&
  R.all (fun t => t.length ≤ 3) &&
  ws.all (Short.checksWord R p) &&
  ws.all (fun w => decide (RootSpec R x.root x.mode (pickHue w))) &&
  (x.mask ||| Short.masks R p ws == (1 <<< (3^p.length)) - 1)

theorem of_words {x : ProfileEntry} {R : Table} {ws : List ℕ}
    (h : x.checkWords R ws = true) (v : ℕ → ℕ)
    (hv : x.mask.testBit (encode ((slots R x.root).map v)) = false) :
    Profile R x.root x.mode v := by
  rw [encode_project] at hv
  simp only [checkWords,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ht,hb⟩,hw⟩,hr⟩,hc⟩ := h
  have ha : (x.mask ||| Short.masks R (slots R x.root) ws).testBit
      (project v (slots R x.root)) = true := by
    rw [hc,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (project_lt v _)
  rw [Nat.testBit_or,hv,Bool.false_or] at ha
  obtain ⟨w,mem,hl,hg⟩ := Short.masks_sound ht hw ha
  refine ⟨_,hl,of_decide_eq_true (List.all_eq_true.mp hr w mem),fun i hi he hd => hg i ?_⟩
  rw [slots,List.mem_filter,List.mem_range,decide_eq_true_eq]
  refine ⟨hi,he,?_⟩
  have hl := of_decide_eq_true (List.all_eq_true.mp hb _ (List.getElem_mem hi))
  have hc : (typed R i).card = R[i].length := by
    unfold typed
    rw [List.toFinset_card_of_nodup ((Short.table_ok ht).2 i),List.getElem?_eq_getElem hi,
      Option.getD_some]
  rw [hc] at hd
  rw [List.getElem?_eq_getElem hi,Option.getD_some]
  omega

/-- The H response at the original leaf is already a consequence of Oct.masks. -/
def checkEntry (x : ProfileEntry) (k : ℕ) (ws : List ℕ) : Bool :=
  if x.mode = 3 ∧ planY k = some x.root then
    decide ((typed (sheet k).rows x.root).card = 1 ∧ x.mask = misses k)
  else x.checkWords (sheet k).rows ws

theorem of_entry {k : ℕ} {x : ProfileEntry} {ws : List ℕ} (hk : k < 84)
    (h : x.checkEntry k ws = true) (v : ℕ → ℕ)
    (hv : x.mask.testBit (encode ((slots (sheet k).rows x.root).map v)) = false) :
    Profile (sheet k).rows x.root x.mode v := by
  unfold checkEntry at h
  split at h
  · next hh =>
    obtain ⟨hd,hm⟩ := of_decide_eq_true h
    rw [hm] at hv
    have ha : Answers (sheet k).rows x.root v := by
      by_contra hn
      have hu := masks hk hh.2 v hn
      rw [hv] at hu
      contradiction
    obtain ⟨c,hl,hy,hp,ho⟩ := ha
    rw [hh.1]
    exact ⟨c,hl,⟨hd,hy,hp⟩,ho⟩
  · exact of_words h v hv

end ProfileEntry
end Chroma.Divide
end

/- OctTuneProof -/
section
namespace Chroma.Oct
open Finset Chroma.Frame Short

namespace RootTuning

/-- Each word fixes the root at the top hue and the outside colour at zero. -/
private def good (s : Table) (i : ℕ) (c : ℕ → Hue) : Prop :=
  c i = topHue ∧ ∀ j < s.length, let r := typed s j
    c j ∉ r.image c ∧
    if j = i then (insert 0 (r.image c)).card = 2
    else if r.card = 3 then (r.image c).card = 2
    else c j ≠ topHue ∧ (insert topHue (r.image c)).card = 2

private instance (s : Table) (i : ℕ) (c : ℕ → Hue) : Decidable (good s i c) := by
  unfold good
  infer_instance

/-- Each other deficient vertex attains zero in some word. -/
private def cover (s : Table) (i : ℕ) (l : List ℕ) : Prop :=
  l ≠ [] ∧ (∀ z ∈ l, good s i (Graft.hue z)) ∧
  ∀ j < s.length, j ≠ i → (typed s j).card ≤ 2 → ∃ z ∈ l, Graft.hue z j = 0

private instance (s : Table) (i : ℕ) (l : List ℕ) : Decidable (cover s i l) := by
  unfold cover
  infer_instance

/-- An alternative certificate gives a cut with one edge incident to the root. -/
private def cut (s : Table) (i : ℕ) (A : Finset ℕ) : Prop :=
  A ⊆ range s.length ∧ i ∈ A ∧ (typed s i ∩ A).card = 1 ∧
  ∀ j ∈ A, j ≠ i → typed s j ⊆ A

private instance (s : Table) (i : ℕ) (A : Finset ℕ) : Decidable (cut s i A) := by
  unfold cut
  infer_instance

private def ready (s p : Table) : Prop :=
  ∀ i < s.length, (typed s i).card = 2 →
    cover s i (p[i]?.getD []) ∨ cut s i (typed p i)

private instance (s p : Table) : Decidable (ready s p) := by
  unfold ready
  infer_instance

private def book : ℕ → List Table
  | 3 =>
    [[],
     [[19,7],[28,13],[52,49]]]
  | 4 =>
    [[[],[76],[112]]]
  | 5 =>
    [[[83,263],[92,269],[308,113],[449,212],[833,788]],
     [[13379,13331],[13388,13340],[7220,7217],[7364,7361],[0,1,4,5]],
     [[],[],[305,116]]]
  | 6 =>
    [[[54279,49491],[54285,49500],[54324,49521],[54465,49620],[29505,29460],[31809,31764]],
     [[250947,250131],[250956,250140],[226356,225585],[226500,225729],[127812,127761],[130116,130065]],
     [[],[1054,334,1564],[1078,370,1204],[1232,453],[1796,849]],
     [[],[54284],[54320],[28881,13764],[1,2,4,6]]]
  | 7 =>
    [[[4179,1287],[4188,1293],[1332,4209],[1473,4308],[4929,1812],[7188,3393],[13332,12609]],
     [[223239,205395,214151],[223245,205404,214061],[214068,201073],[214209,201172],[115521,115476],[117825,117780],[0,1,2,3,6,7]],
     [[512275,1295431],[512284,1295437],[1298740,509041],[2052289,1000660],[2052865,1001236],[3525889,3263572],[3535105,3272788]],
     [[2048323,1004563],[2048332,1004572],[3523636,3264817],[3523780,3264961],[1557316,1557265],[1559620,1559569],[1306948,521233]],
     [[2048067,2048019],[2048076,2048028],[3522612,3522609],[3522756,3522753],[0,1,4,7],[2,3,5,8],[1306948,521233]],
     [[],[],[9520,4218],[1480,4313,4817],[4930,1814,1940]],
     [[],[],[5176,5682],[5314,5832],[4881,1860]],
     [[],[],[217137,202032],[115908,54720],[0,2,4,5,7]],
     [[],[217116,201036],[217140,201072],[217296,201156],[217860,201552],[56580,117841]],
     [[],[186444,114974],[54384,114997],[115922,53702,54500],[217860,213841],[220164,216145]],
     [[],[119052,118860],[121136,118898],[217298,214214,219344],[217874,214790,219920],[56592,117829]],
     [[],[1003788,1003596],[1003824,1003632],[905424,905412],[906000,905988],[1301776,511045]]]
  | _ => []

private theorem checked : ∀ b < 8, ∀ k < (forests true b).length,
    ready ((forests true b)[k]?.getD []) ((book b)[k]?.getD []) := by
  decide +kernel

variable {V : Type} [DecidableEq V] {W : Frame V} {s : Table} {f : ℕ → V} {i : ℕ}

/-- The cut choice isolates a singleton block. -/
private theorem singleton (m : W.Models s f) (hw : WellFormed s) (hi : i < s.length)
    (hd : (W.nb (f i)).card = 2) {A : Finset ℕ} (h : cut s i A) :
    W.Block {f i} := by
  obtain ⟨ha,hm,hc,ha'⟩ := h
  let T := A.image f
  have ht : f i ∈ T := mem_image_of_mem f hm
  have hs : T ⊆ W.verts := by rw [m.verts]; exact image_mono f ha
  have he : ((W.restrict T).nb (f i)).card = 1 := by
    have inj := m.inj.mono (Set.union_subset (coe_subset.mpr (hw i hi)) (coe_subset.mpr ha))
    rw [W.restrict_nb ht,m.nb i hi,← image_inter_of_injOn _ _ inj,
      card_image_of_injOn (m.inj.mono (coe_subset.mpr (inter_subset_right.trans ha))),hc]
  have cross : W.cross T = 1 := by
    rw [Frame.cross,sum_eq_single_of_mem _ ht]
    · have eq := card_sdiff_add_card_inter (W.nb (f i)) T
      rw [← W.restrict_nb ht,he,hd] at eq
      omega
    · intro x hx hne
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      have sub : W.nb (f j) ⊆ T := by
        rw [m.nb j (mem_range.mp (ha hj))]
        exact image_mono f (ha' j hj (fun e => hne (congrArg f e)))
      rw [sdiff_eq_empty_iff_subset.mpr sub,card_empty]
  obtain ⟨_,_,bridge⟩ := get_bridge hs cross
  exact bridge.block_of_left (block_singleton (mem_inter.mpr ⟨hs ht,ht⟩) he.le)

private theorem realize (m : W.Models s f) (hw : WellFormed s) (hi : i < s.length)
    (hd : (W.nb (f i)).card = 2) {c : ℕ → Hue} (h : good s i c) :
    ∃ d, W.Rooted d (f i) 0 ∧ d (f i) = topHue ∧ ∀ j < s.length, d (f j) = c j := by
  classical
  let d := c ∘ Function.invFunOn f (↑(range s.length) : Set ℕ)
  have at_f (j : ℕ) (hj : j < s.length) : d (f j) = c j :=
    congrArg c (m.inj.leftInvOn_invFunOn (mem_range.mpr hj))
  have row (j : ℕ) (hj : j < s.length) :
      (W.nb (f j)).image d = (typed s j).image c := by
    rw [m.nb j hj,image_image]
    exact image_congr fun k hk => at_f _ (mem_range.mp (hw j hj hk))
  refine ⟨d,⟨?_,?_,?_⟩,(at_f _ hi).trans h.1,at_f⟩
  · intro x y hy eq
    have hx := W.src hy
    rw [m.verts] at hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    replace hj := mem_range.mp hj
    apply (h.2 j hj).1
    rw [← at_f j hj,← row j hj,eq]
    exact mem_image_of_mem d hy
  · rw [Front,at_f i hi,h.1,ite_eq_left hd,row i hi]
    exact ⟨by decide,by simpa only [ite_true] using (h.2 i hi).2⟩
  · intro x hx hne
    rw [m.verts] at hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    replace hj := mem_range.mp hj
    have ne : j ≠ i := fun e => hne (congrArg f e)
    rw [Local,at_f j hj,row j hj,m.nb j hj,m.copy.card hj hw]
    simpa only [ite_eq_right ne] using (h.2 j hj).2

private theorem apply_cover (m : W.Models s f) (hw : WellFormed s) (hi : i < s.length)
    (hd : (W.nb (f i)).card = 2) {l : List ℕ} (h : cover s i l) :
    Tunable W (f i) := by
  obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil l h.1
  obtain ⟨c,hc,he,_⟩ := realize m hw hi hd (h.2.1 z hz)
  have root : W.TopRoot (f i) := ⟨c,0,by decide,he,hc⟩
  refine ⟨root,?_⟩
  intro t ht x hx hn dx u hu
  by_cases eq : t = u
  · subst u
    rw [m.verts] at hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    replace hj := mem_range.mp hj
    rw [m.nb j hj,m.copy.card hj hw] at dx
    obtain ⟨a,ha,ha'⟩ := h.2.2 j hj (fun e => hn (congrArg f e)) dx
    obtain ⟨d,hr,hr',hd'⟩ := realize m hw hi hd (h.2.1 a ha)
    let e := Equiv.swap (0 : Hue) t
    have fix : e topHue = topHue := Equiv.swap_apply_of_ne_of_ne (by decide) ht.symm
    have et : e 0 = t := Equiv.swap_apply_left _ _
    have hp := hr.permute e fix
    rw [et] at hp
    exact ⟨e ∘ d,hp,by rw [Function.comp_apply,hr',fix],
      by rw [Function.comp_apply,hd' j hj,ha',et]⟩
  exact root.with_finite hx hn dx ht hu eq

theorem sound {b : ℕ} (hb : b ≤ 7) (hs : s ∈ forests true b) (m : W.Models s f)
    {r : V} (hr : r ∈ W.verts) (hd : (W.nb r).card ≤ 2) (ho : onRing W r) :
    Tunable W r := by
  have h2 : (W.nb r).card = 2 := by
    by_contra e
    exact ho (block_singleton hr (by omega))
  rw [m.verts] at hr
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
  replace hi := mem_range.mp hi
  have hw := forest_wf (by omega) hs
  have d : (typed s i).card = 2 := by rwa [m.nb i hi,m.copy.card hi hw] at h2
  obtain ⟨k,hk,ek⟩ := List.getElem_of_mem hs
  have h := checked b (by omega) k hk
  rw [List.getElem?_eq_getElem hk,Option.getD_some,ek] at h
  exact apply_cover m hw hi h2 ((h i hi d).resolve_right (fun e => ho (singleton m hw hi h2 e)))

end RootTuning

variable {V : Type} [DecidableEq V] {G : Frame V} {S : Finset V} {r : V}

theorem tune (H : G.LongStage) (hs : S ⊂ G.verts) (hl : (G.restrict S).Linked 1)
    (hb : ¬ (G.restrict S).Filled) (hn : (G.restrict S).holes ≤ 7) (hr : r ∈ S)
    (hd : ((G.restrict S).nb r).card ≤ 2) (ho : onRing (G.restrict S) r) :
    Tunable (G.restrict S) r := by
  obtain ⟨_,ha,_,m⟩ := H.toHigh.forests (no4 := true) hs hl hb
    (by simp only [ite_true]; omega) (fun _ => H.four_free)
  exact RootTuning.sound hn ha m (mem_inter.mpr ⟨hs.1 hr,hr⟩) hd ho

end Chroma.Oct
end

/- OctCoarseFree -/
section
namespace Chroma.Oct.Coarse

/-- The masks for names with at least one and at least two available ports. -/
abbrev Free := ℕ × ℕ

def initial (s : List ℕ) : Free :=
  (Reject.mark s, Reject.mark (s.filter fun j => 2 ≤ s.count j))

def usable (f : Free) (m : ℕ) : Bool := (f.1 &&& m) == m

/-- A legal choice spends a single port at each of its distinct names. -/
def spend (f : Free) (m : ℕ) : Free :=
  let r := f.1 ^^^ m
  (r ||| f.2, f.2 &&& r)

def FreeFor (f : Free) (s : List ℕ) : Prop :=
  ∀ j, s.count j ≤ 2 ∧ (1 ≤ s.count j → f.1.testBit j = true) ∧
    (2 ≤ s.count j → f.2.testBit j = true)

end Chroma.Oct.Coarse
end

/- OctCoarseFreeProof -/
section
namespace Chroma.Oct.Coarse

theorem initial_for (s : List ℕ) (hs : ∀ j, s.count j ≤ 2) : FreeFor (initial s) s := by
  intro j
  refine ⟨hs j,fun h => Reject.mark_spec.mpr (List.count_pos_iff.mp h),?_⟩
  intro h
  exact Reject.mark_spec.mpr (List.mem_filter.mpr
    ⟨List.count_pos_iff.mp (by omega),decide_eq_true h⟩)

private theorem count_list_port {l : List ℕ} (hn : l.Nodup) (j : ℕ) :
    l.count j = if (Reject.mark l).testBit j then 1 else 0 := by
  split
  · rename_i h
    have h1 := List.count_pos_iff.mpr (Reject.mark_spec.mp h)
    have h2 := List.nodup_iff_count_le_one.mp hn j
    omega
  · rename_i h
    exact List.count_eq_zero_of_not_mem (fun e => h (Reject.mark_spec.mpr e))

theorem spend_for {f : Free} {l s t : List ℕ} (fr : FreeFor f s) (p : s.Perm (l++t))
    (hn : l.Nodup) :
    usable f (Reject.mark l) = true ∧ FreeFor (spend f (Reject.mark l)) t := by
  have cost (j : ℕ) :
      s.count j = (if (Reject.mark l).testBit j then 1 else 0) + t.count j := by
    rw [p.count_eq j,List.count_append,count_list_port hn]
  constructor
  · rw [usable,beq_iff_eq]
    apply Nat.eq_of_testBit_eq
    intro j
    have e := cost j
    rw [Nat.testBit_and]
    cases h : (Reject.mark l).testBit j with
    | false => simp
    | true =>
      simp only [h,ite_true] at e
      rw [(fr j).2.1 (by omega),Bool.and_true]
  intro j
  have e := cost j
  obtain ⟨h0,h1,h2⟩ := fr j
  simp only [spend,Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor]
  cases h : (Reject.mark l).testBit j with
  | false =>
    simp only [h,Bool.false_eq_true,ite_false,Nat.zero_add] at e
    refine ⟨by omega,?_,?_⟩
    · intro ht
      simp [h1 (by omega)]
    · intro ht
      simp [h1 (by omega),h2 (by omega)]
  | true =>
    simp only [h,ite_true] at e
    refine ⟨by omega,?_,by omega⟩
    intro ht
    simp [h2 (by omega)]

theorem freeFor_perm {f : Free} {s t : List ℕ} (e : s.Perm t) (fr : FreeFor f s) :
    FreeFor f t := by
  intro j
  rw [← e.count_eq j]
  exact fr j

theorem freeFor_front {f : Free} {s t : List ℕ} (fr : FreeFor f (s ++ t)) :
    FreeFor f s := by
  intro j
  have hj := fr j
  rw [List.count_append] at hj
  exact ⟨by omega,fun h => hj.2.1 (by omega),fun h => hj.2.2 (by omega)⟩

private theorem hand_nodup_free (q : ℕ) (h : Bool) : (hand q h).Nodup := by
  have hn : ((List.range q).drop 2).Nodup := List.nodup_range.sublist (List.drop_sublist ..)
  have lt : ∀ j ∈ (List.range q).drop 2, j < q :=
    fun j hj => List.mem_range.mp (List.mem_of_mem_drop hj)
  cases h with
  | false => simpa [hand] using hn
  | true =>
    have ha : q ∉ (List.range q).drop 2 := fun e => (lt q e).false
    have hb : q+1 ∉ (List.range q).drop 2 := fun e => by have := lt _ e; omega
    simp only [hand,ite_true,List.cons_append,List.nil_append]
    refine List.nodup_cons.mpr ⟨by simp [ha],List.nodup_append.mpr ⟨hn,by simp,?_⟩⟩
    intro x hx y hy he
    rw [List.mem_singleton] at hy
    exact hb (hy ▸ he ▸ hx)

private theorem hand_bound_free {q j : ℕ} {h : Bool} (hj : j ∈ hand q h) : j < room q h := by
  have lower {x : ℕ} (hx : x ∈ (List.range q).drop 2) : x < q :=
    List.mem_range.mp (List.mem_of_mem_drop hx)
  cases h <;> simp [hand,room] at hj ⊢
  · exact lower hj
  · rcases hj with rfl|e|rfl
    · omega
    · have := lower e
      omega
    · omega

private theorem double_seat_count (o n j : ℕ) :
    ((List.range n).flatMap fun k => [o+k,o+k]).count j =
      if o ≤ j ∧ j < o+n then 2 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,List.count_append,ih]
    by_cases e : j = o+n
    · subst j
      simp
    · rw [List.count_eq_zero_of_not_mem (by simp [e])]
      split <;> split <;> omega

theorem seats_count (q : ℕ) (h : Bool) (N : List ℕ) (j : ℕ) :
    (seats q h N).count j ≤ 2 := by
  rw [seats,List.count_append,double_seat_count]
  split
  · rename_i hj
    have out : j ∉ (hand q h).filter (fun i => i ∉ N) :=
      fun e => (hand_bound_free (List.mem_filter.mp e).1).not_ge hj.1
    rw [List.count_eq_zero_of_not_mem out]
  · exact (List.nodup_iff_count_le_one.mp ((hand_nodup_free q h).filter _) j).trans (by decide)

end Chroma.Oct.Coarse
end

/- OctGeoFast -/
section
namespace Chroma.Oct.Coarse

structure Geo where
  single : ℕ
  pairs : ℕ
  rest : List ℕ

namespace Geo

def good (e : ℕ × ℕ) : Bool := decide (e.1 < 8 ∧ e.2 < 16)
def addr (e : ℕ × ℕ) : ℕ := 16 * e.1 + e.2
def atPair (e d : ℕ × ℕ) : ℕ := 128 * addr e + addr d

def singles : Links → List ℕ
  | [e] => [addr e]
  | _ => []

def doubles : Links → List ℕ
  | [e,d] => [atPair e d]
  | _ => []

def others : Links → Option ℕ
  | [_] | [_,_] => none
  | B => some (Reject.mark (B.map addr))

def stripes : ℕ := Reject.mark ((List.range 128).map (128 * ·))
def strip : ℕ := Reject.mark (List.range 128)

/-- One column in the bottom 128 by 128 square and one row in the top square. -/
def cell (e : ℕ × ℕ) : ℕ :=
  if good e then (stripes <<< addr e) ||| (strip <<< (16384 + 128 * addr e)) else 0

end Geo

def edgeMask : Links → ℕ
  | [] => 0
  | e::E => Geo.cell e ||| edgeMask E

def geometry (blocks : List Links) : Geo :=
  let bs := blocks.filter (·.all Geo.good)
  ⟨Reject.mark (bs.flatMap Geo.singles), Reject.mark (bs.flatMap Geo.doubles),
    bs.filterMap Geo.others⟩

def bad (g : Geo) (m : ℕ) : Bool :=
  (g.single &&& m != 0) || (g.pairs &&& m &&& (m >>> 16384) != 0) ||
    g.rest.any (fun e => e &&& m == e)

theorem edgeMask_append (A B : Links) : edgeMask (A ++ B) = edgeMask A ||| edgeMask B := by
  induction A with
  | nil => simp [edgeMask]
  | cons z A ih => rw [List.cons_append,edgeMask,edgeMask,ih,Nat.or_assoc]

end Chroma.Oct.Coarse
end

/- OctGeoFastSound -/
section
namespace Chroma.Oct.Coarse

namespace Geo

private theorem ltAddr {d : ℕ × ℕ} (hd : good d = true) : addr d < 128 := by
  simp only [good,decide_eq_true_eq] at hd
  unfold addr
  omega

private theorem injectAddr {d e : ℕ × ℕ} (hd : good d = true) (he : good e = true)
    (eq : addr d = addr e) : d = e := by
  simp only [good,decide_eq_true_eq] at hd he
  unfold addr at eq
  exact Prod.ext (by omega) (by omega)

private theorem detect {d : ℕ × ℕ} {E : Links} {a i : ℕ}
    (hd : good d = true) (ha : a < 128)
    (pos : i = 128 * a + addr d ∨ i = 16384 + (128 * addr d + a))
    (hit : (edgeMask E).testBit i = true) : d ∈ E := by
  induction E with
  | nil => simp [edgeMask] at hit
  | cons e E ih =>
    rw [edgeMask,Nat.testBit_or,Bool.or_eq_true] at hit
    rcases hit with hit|hit
    · apply List.mem_cons.mpr
      left
      unfold cell at hit
      split at hit
      · rename_i he
        apply injectAddr hd he
        have := ltAddr hd
        have := ltAddr he
        simp only [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,
          decide_eq_true_eq,stripes,strip,Reject.mark_spec,List.mem_range,List.mem_map] at hit
        rcases hit with ⟨_,j,hj,hj'⟩|⟨_,hj⟩
        · omega
        omega
      simp at hit
    exact List.mem_cons_of_mem e (ih hit)

private theorem clearMask {x y : ℕ}
    (sep : ∀ i, x.testBit i = true → y.testBit i = true → False) : x &&& y = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,Nat.zero_testBit,Bool.and_eq_false_iff]
  by_cases hx : x.testBit i = true
  · right
    cases hy : y.testBit i
    · rfl
    · exact False.elim (sep i hx hy)
  exact .inl (by simpa using hx)

variable {D E : Links} {blocks : List Links}

private theorem clearSingles (sub : E ⊆ D) (ok : ∀ B ∈ blocks, ¬ B ⊆ D) :
    (geometry blocks).single &&& edgeMask E = 0 := by
  apply clearMask
  intro i hi hm
  obtain ⟨B,hB,hi⟩ := List.mem_flatMap.mp (Reject.mark_spec.mp hi)
  obtain ⟨hb,hg⟩ := List.mem_filter.mp hB
  apply ok B hb
  unfold singles at hi
  split at hi
  · rename_i d
    have hd := List.all_eq_true.mp hg d (by simp)
    rw [List.mem_singleton] at hi
    have hd' := detect (E := E) hd (a := 0) (by decide) (.inl (by simpa using hi)) hm
    simp [sub hd']
  contradiction

private theorem clearPairs (sub : E ⊆ D) (ok : ∀ B ∈ blocks, ¬ B ⊆ D) :
    (geometry blocks).pairs &&& edgeMask E &&& (edgeMask E >>> 16384) = 0 := by
  rw [Nat.and_assoc]
  apply clearMask
  intro i hi hm
  rw [Nat.testBit_and,Bool.and_eq_true,Nat.testBit_shiftRight] at hm
  obtain ⟨B,hB,hi⟩ := List.mem_flatMap.mp (Reject.mark_spec.mp hi)
  obtain ⟨hb,hg⟩ := List.mem_filter.mp hB
  apply ok B hb
  unfold doubles at hi
  split at hi
  · rename_i e d
    have he := List.all_eq_true.mp hg e (by simp)
    have hd := List.all_eq_true.mp hg d (by simp)
    rw [List.mem_singleton] at hi
    have hd' := detect hd (ltAddr he) (.inl hi) hm.1
    have he' := detect he (ltAddr hd) (.inr (congrArg (16384 + ·) hi)) hm.2
    simp [sub hd',sub he']
  contradiction

private theorem clearRest (sub : E ⊆ D) (ok : ∀ B ∈ blocks, ¬ B ⊆ D) :
    (geometry blocks).rest.any (fun e => e &&& edgeMask E == e) = false := by
  apply List.any_eq_false.mpr
  intro m hm hm'
  obtain ⟨B,hB,hm⟩ := List.mem_filterMap.mp hm
  obtain ⟨hb,hg⟩ := List.mem_filter.mp hB
  have eq : m = Reject.mark (B.map addr) := by
    unfold others at hm
    split at hm
    · contradiction
    · contradiction
    · exact (Option.some.inj hm).symm
  subst m
  apply ok B hb
  intro d hd
  have hbit : (Reject.mark (B.map addr)).testBit (addr d) = true :=
    Reject.mark_spec.mpr (List.mem_map.mpr ⟨d,hd,rfl⟩)
  have hz := congrArg (fun x : ℕ => x.testBit (addr d)) (beq_iff_eq.mp hm')
  simp only [Nat.testBit_and,hbit,Bool.true_and] at hz
  exact sub (detect (List.all_eq_true.mp hg d hd) (a := 0) (by decide) (.inl (by simp)) hz)

end Geo

theorem no_bad {D E : Links} {blocks : List Links}
    (sub : E ⊆ D) (ok : ∀ B ∈ blocks, ¬ B ⊆ D) :
    bad (geometry blocks) (edgeMask E) = false := by
  rw [bad,Geo.clearSingles sub ok,Geo.clearPairs sub ok,Geo.clearRest sub ok]
  rfl

end Chroma.Oct.Coarse
end
