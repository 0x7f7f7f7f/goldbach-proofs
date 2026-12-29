import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

namespace OddCubic
open Finset
abbrev U := Fin 27

def lo : List ℕ := [431,483,562,1078,1131,1238,1727,1992,2428,2561,3104,3236,3369,3858,3937,4771,4851,5446,6095,6255,7604,7657,8412]
def hi : List ℕ := [457,536,1025,1290,1780,1833,1966,2402,2587,2667,3156,3262,3832,3911,4071,4745,5420,5553,6121,6902,6955,9114]

-- Entries are packed from the least significant end in row order.
-- Zero means empty support. Codes 1 through 27 give positive entries
-- at indices 0 through 26, and 28 through 54 give negative entries.
-- The equality matchC below checks this encoding against both lists.
def read6 (n i : ℕ) : ℕ := (n >>> (6*i)) % 64

def tab (i j : U) := read6
  0x4000001d0c07c50078ca99000000000000000070000009e0001008620099cdb000000000000000400027800000201802240293d200000000001c08000000400502100002530e013bc000000000101e00001f0200060000002e8aae01500000000074301f16100000000000002b46d5300000000017400000000008808c024a9e9000000c5700001c0030000000001c020090098d3c0000580cc000009e0000001e3240000000010b1200003260000004001f0001c000000094b3280004c00310006407000001400230000252c000ea80b80016000035040000021000240000328a4f0004c00310000006c000201f0001c0025300000400b00014000c806400007840008800002e8000ac0440000c00018d00000080020000200940a40ac0000b4050003200068001e0050008c000b00f400000480030000600d4001d00000600090030e00044048002f0005c0000d800c0021000240028a80b00b400005400330006c000012000000a9900004c000002f5400000346800007c01800009cdb00b800005300000000190360000058400000293d24c0014c00000000000d5b0000000222252eb0000000310000005f3019d4000000000702432844000001600003260003401b0000000008c900eaad000031000c980000006b600000000000a9e902e5005b2000000d00d406c000000000000098d3d3030c40600000640680d80000000000000010b12bd5017cc06756c0000000000000000000000
  (27*i.val+j.val)

def idx (n : ℕ) : U := ⟨(n-1) % 27, Nat.mod_lt _ (by decide)⟩
def sg (n : ℕ) : ℤ := if n = 0 then 0 else if n ≤ 27 then 1 else -1
def ci (i j k : U) := if idx (tab i j) = k then sg (tab i j) else 0

def raw (i j k : U) : ℤ :=
  let a := min i (min j k)
  let b := max i (max j k)
  let z := 729*a.val + 27*(i.val+j.val+k.val-a.val-b.val) + b.val
  if z ∈ lo then 1 else if z ∈ hi then -1 else 0

def rot (n : ℕ) (i : U) := idx (read6 n i.val)
def signI (n : ℕ) (i : U) := sg (read6 n i.val)

-- A signed permutation preserves the cubic if it transports each
-- supported pair to the corresponding signed third index.
def Good (n : ℕ) : Prop :=
  (∀ i, rot n (rot n i) = i ∧ signI n i * signI n i = 1) ∧
  ∀ i j, let z := tab i j
         let w := tab (rot n i) (rot n j)
         sg w = signI n i * signI n j * signI n (idx z) * sg z ∧
           (z ≠ 0 → idx w = rot n (idx z))

instance (n : ℕ) : Decidable (Good n) := by unfold Good; infer_instance

theorem allU (P : U → Prop)
  (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) (h8 : P 8) (h9 : P 9) (h10 : P 10) (h11 : P 11) (h12 : P 12) (h13 : P 13) (h14 : P 14) (h15 : P 15) (h16 : P 16) (h17 : P 17) (h18 : P 18) (h19 : P 19) (h20 : P 20) (h21 : P 21) (h22 : P 22) (h23 : P 23) (h24 : P 24) (h25 : P 25) (h26 : P 26) :
    ∀ i, P i
  | 0 => h0
  | 1 => h1
  | 2 => h2
  | 3 => h3
  | 4 => h4
  | 5 => h5
  | 6 => h6
  | 7 => h7
  | 8 => h8
  | 9 => h9
  | 10 => h10
  | 11 => h11
  | 12 => h12
  | 13 => h13
  | 14 => h14
  | 15 => h15
  | 16 => h16
  | 17 => h17
  | 18 => h18
  | 19 => h19
  | 20 => h20
  | 21 => h21
  | 22 => h22
  | 23 => h23
  | 24 => h24
  | 25 => h25
  | 26 => h26
  | ⟨n+27,h⟩ => by omega

def g21 : ℕ := 0x1b519457330d53b73ae13a8c5f2a40a23e02c38dc
theorem good21 : Good g21 := by decide +kernel
def g34 : ℕ := 0x1b6995544f3cb149140f38d30b286144923883081
theorem good34 : Good g34 := by decide +kernel
def g28 : ℕ := 0x186996d75b040bb6c52a2288932a43a77a07e175c
theorem good28 : Good g28 := by decide +kernel
def g26 : ℕ := 0x1b6986575b04aa52caee3a826620c2a286079f75c
theorem good26 : Good g26 := by decide +kernel
def g27 : ℕ := 0x1b6196975b0b28b6faea92e3268a98e585e7e075c
theorem good27 : Good g27 := by decide +kernel
def g12 : ℕ := 0xd2d96075951130d140f076335289232185bed0a9
theorem good12 : Good g12 := by decide +kernel

-- Successive stabilizers reduce the first, second and third indices.
-- Each step records a generator and an already established case.
theorem orbit0 (P : U → Prop)
    (h : ∀ n, Good n → ∀ i, P i → P (rot n i))
    (p0 : P 0) : ∀ i, P i := by
  have p13 : P 13 := h g12 good12 0 p0
  have p7 : P 7 := h g28 good28 13 p13
  have p8 : P 8 := h g27 good27 13 p13
  have p1 : P 1 := h g21 good21 7 p7
  have p4 : P 4 := h g34 good34 7 p7
  have p9 : P 9 := h g26 good26 7 p7
  have p5 : P 5 := h g34 good34 8 p8
  have p11 : P 11 := h g26 good26 8 p8
  have p2 : P 2 := h g27 good27 4 p4
  have p6 : P 6 := h g27 good27 9 p9
  have p14 : P 14 := h g21 good21 5 p5
  have p21 : P 21 := h g21 good21 11 p11
  have p3 : P 3 := h g26 good26 2 p2
  have p17 : P 17 := h g12 good12 2 p2
  have p22 : P 22 := h g12 good12 6 p6
  have p18 : P 18 := h g26 good26 14 p14
  have p10 : P 10 := h g21 good21 3 p3
  have p19 : P 19 := h g12 good12 3 p3
  have p12 : P 12 := h g27 good27 18 p18
  have p25 : P 25 := h g12 good12 10 p10
  have p15 : P 15 := h g28 good28 19 p19
  have p16 : P 16 := h g27 good27 19 p19
  have p26 : P 26 := h g12 good12 12 p12
  have p23 : P 23 := h g27 good27 25 p25
  have p20 : P 20 := h g34 good34 23 p23
  have p24 : P 24 := h g26 good26 23 p23
  exact allU P p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26

theorem orbit1 (P : U → Prop)
    (h : ∀ n, Good n → rot n 0 = 0 → ∀ i, P i → P (rot n i))
    (p0 : P 0) (p1 : P 1) (p15 : P 15) : ∀ i, P i := by
  have p7 : P 7 := h g21 good21 rfl 1 p1
  have p4 : P 4 := h g34 good34 rfl 7 p7
  have p13 : P 13 := h g28 good28 rfl 7 p7
  have p9 : P 9 := h g26 good26 rfl 7 p7
  have p2 : P 2 := h g27 good27 rfl 4 p4
  have p8 : P 8 := h g27 good27 rfl 13 p13
  have p6 : P 6 := h g27 good27 rfl 9 p9
  have p5 : P 5 := h g28 good28 rfl 2 p2
  have p3 : P 3 := h g26 good26 rfl 2 p2
  have p11 : P 11 := h g26 good26 rfl 8 p8
  have p14 : P 14 := h g21 good21 rfl 5 p5
  have p10 : P 10 := h g21 good21 rfl 3 p3
  have p21 : P 21 := h g21 good21 rfl 11 p11
  have p18 : P 18 := h g26 good26 rfl 14 p14
  have p12 : P 12 := h g27 good27 rfl 18 p18
  have p19 : P 19 := h g28 good28 rfl 15 p15
  have p25 : P 25 := h g21 good21 rfl 19 p19
  have p22 : P 22 := h g34 good34 rfl 19 p19
  have p17 : P 17 := h g26 good26 rfl 19 p19
  have p16 : P 16 := h g27 good27 rfl 19 p19
  have p23 : P 23 := h g27 good27 rfl 25 p25
  have p20 : P 20 := h g34 good34 rfl 23 p23
  have p26 : P 26 := h g28 good28 rfl 23 p23
  have p24 : P 24 := h g26 good26 rfl 23 p23
  exact allU P p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26

theorem orbit2 (P : U → Prop)
    (h : ∀ n, Good n → rot n 0 = 0 → rot n 1 = 1 → ∀ i, P i → P (rot n i))
    (p0 : P 0) (p1 : P 1) (p2 : P 2) (p10 : P 10) (p15 : P 15) (p20 : P 20) : ∀ i, P i := by
  have p5 : P 5 := h g28 good28 rfl rfl 2 p2
  have p3 : P 3 := h g26 good26 rfl rfl 2 p2
  have p4 : P 4 := h g27 good27 rfl rfl 2 p2
  have p8 : P 8 := h g34 good34 rfl rfl 5 p5
  have p6 : P 6 := h g34 good34 rfl rfl 3 p3
  have p7 : P 7 := h g34 good34 rfl rfl 4 p4
  have p11 : P 11 := h g26 good26 rfl rfl 8 p8
  have p13 : P 13 := h g27 good27 rfl rfl 8 p8
  have p9 : P 9 := h g27 good27 rfl rfl 6 p6
  have p18 : P 18 := h g28 good28 rfl rfl 10 p10
  have p21 : P 21 := h g34 good34 rfl rfl 18 p18
  have p14 : P 14 := h g26 good26 rfl rfl 18 p18
  have p12 : P 12 := h g27 good27 rfl rfl 18 p18
  have p19 : P 19 := h g28 good28 rfl rfl 15 p15
  have p22 : P 22 := h g34 good34 rfl rfl 19 p19
  have p17 : P 17 := h g26 good26 rfl rfl 19 p19
  have p16 : P 16 := h g27 good27 rfl rfl 19 p19
  have p23 : P 23 := h g34 good34 rfl rfl 20 p20
  have p26 : P 26 := h g28 good28 rfl rfl 23 p23
  have p24 : P 24 := h g26 good26 rfl rfl 23 p23
  have p25 : P 25 := h g27 good27 rfl rfl 23 p23
  exact allU P p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26

theorem orbit3 (P : U → Prop)
    (h : ∀ n, Good n → rot n 0 = 0 → rot n 15 = 15 → ∀ i, P i → P (rot n i))
    (p0 : P 0) (p1 : P 1) (p5 : P 5) (p15 : P 15) (p16 : P 16) (p26 : P 26) : ∀ i, P i := by
  have p7 : P 7 := h g21 good21 rfl rfl 1 p1
  have p4 : P 4 := h g34 good34 rfl rfl 7 p7
  have p9 : P 9 := h g26 good26 rfl rfl 7 p7
  have p2 : P 2 := h g27 good27 rfl rfl 4 p4
  have p6 : P 6 := h g27 good27 rfl rfl 9 p9
  have p3 : P 3 := h g26 good26 rfl rfl 2 p2
  have p10 : P 10 := h g21 good21 rfl rfl 3 p3
  have p14 : P 14 := h g21 good21 rfl rfl 5 p5
  have p8 : P 8 := h g34 good34 rfl rfl 5 p5
  have p18 : P 18 := h g26 good26 rfl rfl 14 p14
  have p11 : P 11 := h g26 good26 rfl rfl 8 p8
  have p13 : P 13 := h g27 good27 rfl rfl 8 p8
  have p21 : P 21 := h g34 good34 rfl rfl 18 p18
  have p12 : P 12 := h g27 good27 rfl rfl 18 p18
  have p23 : P 23 := h g21 good21 rfl rfl 16 p16
  have p19 : P 19 := h g27 good27 rfl rfl 16 p16
  have p20 : P 20 := h g34 good34 rfl rfl 23 p23
  have p24 : P 24 := h g26 good26 rfl rfl 23 p23
  have p25 : P 25 := h g27 good27 rfl rfl 23 p23
  have p22 : P 22 := h g34 good34 rfl rfl 19 p19
  have p17 : P 17 := h g26 good26 rfl rfl 19 p19
  exact allU P p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26

theorem pairs (P : U → U → Prop)
    (h : ∀ n, Good n → ∀ i j, P i j → P (rot n i) (rot n j))
    (a : P 0 0) (b : P 0 1) (c : P 0 15) : ∀ i j, P i j := by
  apply orbit0 (fun i => ∀ j, P i j)
  · intro n hn i hi j
    simpa only [(hn.1 j).1] using h n hn i (rot n j) (hi _)
  apply orbit1 _ _ a b c
  intro n hn e i hi
  simpa only [e] using h n hn 0 i hi

theorem triples (P : U → U → U → Prop)
    (h : ∀ n, Good n → ∀ i j k, P i j k → P (rot n i) (rot n j) (rot n k))
    (p0_0 : P 0 0 0)
    (p0_1 : P 0 0 1)
    (p0_15 : P 0 0 15)
    (p1_0 : P 0 1 0)
    (p1_1 : P 0 1 1)
    (p1_2 : P 0 1 2)
    (p1_10 : P 0 1 10)
    (p1_15 : P 0 1 15)
    (p1_20 : P 0 1 20)
    (p15_0 : P 0 15 0)
    (p15_1 : P 0 15 1)
    (p15_5 : P 0 15 5)
    (p15_15 : P 0 15 15)
    (p15_16 : P 0 15 16)
    (p15_26 : P 0 15 26) : ∀ i j k, P i j k := by
  apply pairs (fun i j => ∀ k, P i j k)
  · intro n hn i j hij k
    simpa only [(hn.1 k).1] using h n hn i j (rot n k) (hij _)
  · apply orbit1 _ _ p0_0 p0_1 p0_15
    intro n hn e i hi
    simpa only [e] using h n hn 0 0 i hi
  · apply orbit2 _ _ p1_0 p1_1 p1_2 p1_10 p1_15 p1_20
    intro n hn e f i hi
    simpa only [e, f] using h n hn 0 1 i hi
  · apply orbit3 _ _ p15_0 p15_1 p15_5 p15_15 p15_16 p15_26
    intro n hn e f i hi
    simpa only [e, f] using h n hn 0 15 i hi

-- These are integer contractions. The only remaining free indices
-- after the orbit reductions are k and l.
def di (a b : U) : ℤ := if a = b then 1 else 0
def pick (i j : U) (f : U → ℤ) := sg (tab i j) * f (idx (tab i j))
def ti (a b j s : U) :=
  3 * pick j a (ci s b) - 3 * di j b * di s a - di a b * di j s

def testJ (a b j k l : U) :=
  pick k l (ti a b j) + pick l j (ti a b k) + pick j k (ti a b l)

theorem j0_0 : ∀ k l, testJ 0 0 0 k l = 0 := by decide +kernel
theorem j0_1 : ∀ k l, testJ 0 0 1 k l = 0 := by decide +kernel
theorem j0_15 : ∀ k l, testJ 0 0 15 k l = 0 := by decide +kernel
theorem j1_0 : ∀ k l, testJ 0 1 0 k l = 0 := by decide +kernel
theorem j1_1 : ∀ k l, testJ 0 1 1 k l = 0 := by decide +kernel
theorem j1_2 : ∀ k l, testJ 0 1 2 k l = 0 := by decide +kernel
theorem j1_10 : ∀ k l, testJ 0 1 10 k l = 0 := by decide +kernel
theorem j1_15 : ∀ k l, testJ 0 1 15 k l = 0 := by decide +kernel
theorem j1_20 : ∀ k l, testJ 0 1 20 k l = 0 := by decide +kernel
theorem j15_0 : ∀ k l, testJ 0 15 0 k l = 0 := by decide +kernel
theorem j15_1 : ∀ k l, testJ 0 15 1 k l = 0 := by decide +kernel
theorem j15_5 : ∀ k l, testJ 0 15 5 k l = 0 := by decide +kernel
theorem j15_15 : ∀ k l, testJ 0 15 15 k l = 0 := by decide +kernel
theorem j15_16 : ∀ k l, testJ 0 15 16 k l = 0 := by decide +kernel
theorem j15_26 : ∀ k l, testJ 0 15 26 k l = 0 := by decide +kernel

theorem tab_symm : ∀ i j, tab i j = tab j i := by decide +kernel
theorem ci_symm : ∀ i j k, ci i j k = ci i k j := by decide +kernel
-- Only sorted triples require a scan of the two input lists.
theorem sortedC : ∀ i j k, i ≤ j → j ≤ k → ci i j k = raw i j k := by decide +kernel

theorem matchC (i j k : U) : ci i j k = raw i j k := by
  have left (a b c : U) (h : ci b a c = raw b a c) : ci a b c = raw a b c := by
    have e : ci a b c = ci b a c := by unfold ci; rw [tab_symm a b]
    rw [e, h]
    simp only [raw, min_left_comm a b, max_left_comm a b, Nat.add_comm b.val a.val]
  have right (a b c : U) (h : ci a c b = raw a c b) : ci a b c = raw a b c := by
    rw [ci_symm, h]
    simp only [raw, min_comm b c, max_comm b c, Nat.add_assoc, Nat.add_comm b.val c.val]
  rcases le_total i j with ij|ji
  · rcases le_total j k with jk|kj
    · exact sortedC i j k ij jk
    apply right
    rcases le_total i k with ik|ki
    · exact sortedC i k j ik kj
    exact left _ _ _ (sortedC k i j ki ij)
  apply left
  rcases le_total i k with ik|ki
  · exact sortedC j i k ji ik
  apply right
  rcases le_total j k with jk|kj
  · exact sortedC j k i jk ki
  exact left _ _ _ (sortedC k j i kj ji)


noncomputable section
variable {K : Type} [Field K]
def C (i j k : U) : K := (ci i j k : K)
def d (i j : U) : K := if i = j then 1 else 0

theorem c12 (i j k : U) : C (K:=K) i j k = C j i k := by
  unfold C ci
  rw [tab_symm i j]

theorem c23 (i j k : U) : C (K:=K) i j k = C i k j := by
  unfold C
  rw [ci_symm i j k]

theorem cyc (i j k : U) : C (K:=K) i j k = C j k i := by rw [c12, c23 j]

theorem sparse (i j : U) (f : U → K) :
    ∑ k, C i j k * f k = (sg (tab i j) : K) * f (idx (tab i j)) := by
  simp [C, ci, ite_mul]

theorem tenI : ∀ i : U, (List.ofFn fun j => sg (tab i j) * sg (tab i j)).sum = 10 := by
  decide +kernel

theorem gram (i j : U) :
    ∑ a, ∑ b, C i a b * C j a b = if i = j then (10 : K) else 0 := by
  split
  · subst j
    simp_rw [sparse]
    simp only [C, ci, ↓reduceIte]
    have h := tenI i
    rw [List.sum_ofFn] at h
    simpa only [Int.cast_sum, Int.cast_mul, Int.cast_ofNat] using congrArg (Int.cast : ℤ → K) h
  · rename_i h
    apply sum_eq_zero
    intro a _
    apply sum_eq_zero
    intro b _
    rw [cyc i, cyc j]
    unfold C ci
    split <;> split <;> simp_all

def e (n : ℕ) (i : U) : K := (signI n i : K)

theorem e2 {n : ℕ} (h : Good n) (i : U) : e (K:=K) n i * e n i = 1 := by
  unfold e
  rw [← Int.cast_mul, (h.1 i).2, Int.cast_one]

theorem en {n : ℕ} (h : Good n) (i : U) : e (K:=K) n i ≠ 0 :=
  left_ne_zero_of_mul (by rw [e2 h]; exact one_ne_zero : e (K:=K) n i * e n i ≠ 0)

theorem rc {n : ℕ} (h : Good n) (i j k : U) :
    C (K:=K) (rot n i) (rot n j) (rot n k) =
    e n i * e n j * e n k * C i j k := by
  unfold C ci e
  have hi : Function.Injective (rot n) := Function.Involutive.injective (fun x => (h.1 x).1)
  have hh := h.2 i j
  by_cases hz : tab i j = 0
  · have hw := hh.1
    rw [hz] at hw
    simp [hw, hz, show sg 0 = 0 by rfl]
  simp only [hh.2 hz, hi.eq_iff, hh.1]
  split
  · rename_i hk
    rw [hk]
    simp
  · simp

theorem rotate_sum {n : ℕ} (h : Good n) (f : U → K) :
    ∑ i, f i = ∑ i, f (rot n i) :=
  (sum_bijective (rot n) (Function.Involutive.bijective (fun x => (h.1 x).1))
    (by simp) (fun i _ => rfl)).symm

def D (a b j s : U) : K :=
  3 * (∑ u, C j a u * C s b u) - 3 * d j b * d s a - d a b * d j s

theorem Dcast (a b j s : U) : D (K:=K) a b j s = (ti a b j s : K) := by
  unfold D ti pick
  rw [sparse]
  simp [C, di, d]

def act (q : U → U → K) (j k l : U) := ∑ s, C k l s * q j s
def jac (q : U → U → K) (j k l : U) :=
  act q j k l + act q k l j + act q l j k

theorem jac_cast (a b j k l : U) :
    jac (D (K:=K) a b) j k l = (testJ a b j k l : K) := by
  unfold jac act testJ pick
  simp only [sparse, Dcast, Int.cast_add, Int.cast_mul]


theorem rd {n : ℕ} (h : Good n) (i j : U) :
    d (K:=K) (rot n i) (rot n j) = e n i * e n j * d i j := by
  have hi : Function.Injective (rot n) := Function.Involutive.injective (fun x => (h.1 x).1)
  by_cases he : i = j
  · subst j
    simp [d, e2 h]
  simp [d, hi.eq_iff, he]

theorem rD {n : ℕ} (h : Good n) (a b j s : U) :
    D (K:=K) (rot n a) (rot n b) (rot n j) (rot n s) =
      e n a * e n b * e n j * e n s * D a b j s := by
  unfold D
  rw [rotate_sum h]
  simp only [rc h, rd h]
  have he (u : U) :
      e n j * e n a * e n u * C j a u * (e n s * e n b * e n u * C s b u) =
      e n a * e n b * e n j * e n s * (C j a u * C s b u : K) := by
    linear_combination e n a * e n b * e n j * e n s * C j a u * C s b u * e2 (K:=K) h u
  simp_rw [he, ← mul_sum]
  ring

theorem moveJac {n : ℕ} (h : Good n) {p q : U → U → K} (z : K)
    (hp : ∀ i s, p (rot n i) (rot n s) = z * e n i * e n s * q i s)
    (i j k : U) : jac p (rot n i) (rot n j) (rot n k) =
      z * e n i * e n j * e n k * jac q i j k := by
  have ha (a b c : U) : act p (rot n a) (rot n b) (rot n c) =
      z * e n a * e n b * e n c * act q a b c := by
    unfold act
    rw [rotate_sum h, mul_sum]
    apply sum_congr rfl
    intro s _
    rw [rc h, hp]
    linear_combination z * e n a * e n b * e n c * C b c s * q a s * e2 (K:=K) h s
  unfold jac
  rw [ha, ha, ha]
  ring

theorem DJ : ∀ a b j k l, jac (D (K:=K) a b) j k l = 0 := by
  apply triples (fun a b j => ∀ k l, jac (D (K:=K) a b) j k l = 0)
  · intro n hn a b j hh k l
    have hm := moveJac hn (e n a * e n b : K) (rD hn a b) j (rot n k) (rot n l)
    simpa only [(hn.1 k).1, (hn.1 l).1, hh, mul_zero] using hm
  · intro k l; rw [jac_cast, j0_0, Int.cast_zero]
  · intro k l; rw [jac_cast, j0_1, Int.cast_zero]
  · intro k l; rw [jac_cast, j0_15, Int.cast_zero]
  · intro k l; rw [jac_cast, j1_0, Int.cast_zero]
  · intro k l; rw [jac_cast, j1_1, Int.cast_zero]
  · intro k l; rw [jac_cast, j1_2, Int.cast_zero]
  · intro k l; rw [jac_cast, j1_10, Int.cast_zero]
  · intro k l; rw [jac_cast, j1_15, Int.cast_zero]
  · intro k l; rw [jac_cast, j1_20, Int.cast_zero]
  · intro k l; rw [jac_cast, j15_0, Int.cast_zero]
  · intro k l; rw [jac_cast, j15_1, Int.cast_zero]
  · intro k l; rw [jac_cast, j15_5, Int.cast_zero]
  · intro k l; rw [jac_cast, j15_15, Int.cast_zero]
  · intro k l; rw [jac_cast, j15_16, Int.cast_zero]
  · intro k l; rw [jac_cast, j15_26, Int.cast_zero]



-- Skew symmetry and the cyclic relation alone force vanishing.
-- The twisted pullback below lets us use the same orbit reductions.
structure Laws (q : U → U → U → K) : Prop where
  s : ∀ a b t, q a b t + q b a t = 0
  j : ∀ a b c t, jac (q a) b c t = 0

def Van (K : Type) [Field K] (a b c : U) :=
  ∀ q : U → U → U → K, Laws q → q a b c = 0

theorem moveV {n : ℕ} (hn : Good n) (a b c : U) (v : Van K a b c) :
    Van K (rot n a) (rot n b) (rot n c) := by
  intro q h
  let p := fun i j k => e n j * e n k * e n i * q (rot n i) (rot n j) (rot n k)
  have hp : Laws p := by
    constructor
    · intro i j k
      unfold p
      linear_combination e n i * e n j * e n k * h.s (rot n i) (rot n j) (rot n k)
    intro i j k l
    have he (x y : U) : q (rot n i) (rot n x) (rot n y) = e n i * e n x * e n y * p i x y := by
      unfold p
      rw [show ∀ u v w t : K, u*v*w*(v*w*u*t) = (u*u)*(v*v)*(w*w)*t by intros; ring,
        e2 hn, e2 hn, e2 hn, one_mul, one_mul, one_mul]
    have hj := moveJac hn (e n i) he j k l
    rw [h.j] at hj
    exact (mul_eq_zero.mp hj.symm).resolve_left (by simp [en hn])
  have hv := v p hp
  unfold p at hv
  exact (mul_eq_zero.mp hv).resolve_left (by simp [en hn])

section
variable [CharZero K]

theorem selfV (a t : U) : Van K a a t := by
  intro q h
  linear_combination h.s a a t / 2

-- The five edges 1, 10, 5, 6, 14 give an odd cycle of diagonal equations.
theorem diagV : ∀ a b, Van K a b b := by
  apply pairs (fun a b => Van K a b b) (fun _ hn a b => moveV hn a b b)
  · exact selfV _ _
  · intro q h
    have h0 := h.j 0 1 10 26
    unfold jac act at h0
    simp only [sparse] at h0
    change (↑(-1 : ℤ) : K) * q 0 1 1 + (↑(-1 : ℤ) : K) * q 0 10 10 + (↑(-1 : ℤ) : K) * q 0 26 26 = 0 at h0
    push_cast at h0
    have h1 := h.j 0 10 5 22
    unfold jac act at h1
    simp only [sparse] at h1
    change (↑(1 : ℤ) : K) * q 0 10 10 + (↑(1 : ℤ) : K) * q 0 5 5 + (↑(1 : ℤ) : K) * q 0 22 22 = 0 at h1
    push_cast at h1
    have h2 := h.j 0 5 6 25
    unfold jac act at h2
    simp only [sparse] at h2
    change (↑(-1 : ℤ) : K) * q 0 5 5 + (↑(-1 : ℤ) : K) * q 0 6 6 + (↑(-1 : ℤ) : K) * q 0 25 25 = 0 at h2
    push_cast at h2
    have h3 := h.j 0 6 14 19
    unfold jac act at h3
    simp only [sparse] at h3
    change (↑(1 : ℤ) : K) * q 0 6 6 + (↑(1 : ℤ) : K) * q 0 14 14 + (↑(1 : ℤ) : K) * q 0 19 19 = 0 at h3
    push_cast at h3
    have h4 := h.j 0 14 1 24
    unfold jac act at h4
    simp only [sparse] at h4
    change (↑(1 : ℤ) : K) * q 0 14 14 + (↑(1 : ℤ) : K) * q 0 1 1 + (↑(1 : ℤ) : K) * q 0 24 24 = 0 at h4
    push_cast at h4
    have h5 := h.j 26 0 0 15
    unfold jac act at h5
    simp only [sparse] at h5
    change (↑(1 : ℤ) : K) * q 26 0 26 + (↑(1 : ℤ) : K) * q 26 0 26 + (↑(0 : ℤ) : K) * q 26 15 0 = 0 at h5
    push_cast at h5
    have h6 := h.j 22 0 0 20
    unfold jac act at h6
    simp only [sparse] at h6
    change (↑(1 : ℤ) : K) * q 22 0 22 + (↑(1 : ℤ) : K) * q 22 0 22 + (↑(0 : ℤ) : K) * q 22 20 0 = 0 at h6
    push_cast at h6
    have h7 := h.j 25 0 0 16
    unfold jac act at h7
    simp only [sparse] at h7
    change (↑(-1 : ℤ) : K) * q 25 0 25 + (↑(-1 : ℤ) : K) * q 25 0 25 + (↑(0 : ℤ) : K) * q 25 16 0 = 0 at h7
    push_cast at h7
    have h8 := h.j 19 0 0 23
    unfold jac act at h8
    simp only [sparse] at h8
    change (↑(-1 : ℤ) : K) * q 19 0 19 + (↑(-1 : ℤ) : K) * q 19 0 19 + (↑(0 : ℤ) : K) * q 19 23 0 = 0 at h8
    push_cast at h8
    have h9 := h.j 24 0 0 17
    unfold jac act at h9
    simp only [sparse] at h9
    change (↑(1 : ℤ) : K) * q 24 0 24 + (↑(1 : ℤ) : K) * q 24 0 24 + (↑(0 : ℤ) : K) * q 24 17 0 = 0 at h9
    push_cast at h9

    have z26 : q 0 26 26 = 0 := by linear_combination h.s 0 26 26 - h5 / 2
    have z22 : q 0 22 22 = 0 := by linear_combination h.s 0 22 22 - h6 / 2
    have z25 : q 0 25 25 = 0 := by linear_combination h.s 0 25 25 + h7 / 2
    have z19 : q 0 19 19 = 0 := by linear_combination h.s 0 19 19 + h8 / 2
    have z24 : q 0 24 24 = 0 := by linear_combination h.s 0 24 24 - h9 / 2
    linear_combination (-h0 - h1 - h2 - h3 + h4 - z26 + z22 - z25 + z19 - z24) / 2
  · intro q h
    have h0 := h.j 15 0 0 26
    unfold jac act at h0
    simp only [sparse] at h0
    change (↑(1 : ℤ) : K) * q 15 0 15 + (↑(1 : ℤ) : K) * q 15 0 15 + (↑(0 : ℤ) : K) * q 15 26 0 = 0 at h0
    push_cast at h0
    linear_combination h.s 0 15 15 - h0 / 2

theorem allV : ∀ a b c, Van K a b c := by
  apply triples (Van K) (fun _ hn => moveV hn)
  · exact selfV _ _
  · exact selfV _ _
  · exact selfV _ _
  · intro q h
    linear_combination h.s 0 1 0 - diagV 1 0 q h
  · exact diagV _ _
  · intro q h
    have h0 := h.j 0 1 18 22
    unfold jac act at h0
    simp only [sparse] at h0
    change (↑(-1 : ℤ) : K) * q 0 1 2 + (↑(0 : ℤ) : K) * q 0 18 0 + (↑(1 : ℤ) : K) * q 0 22 23 = 0 at h0
    push_cast at h0
    have h1 := h.j 22 0 0 19
    unfold jac act at h1
    simp only [sparse] at h1
    change (↑(-1 : ℤ) : K) * q 22 0 23 + (↑(-1 : ℤ) : K) * q 22 0 23 + (↑(0 : ℤ) : K) * q 22 19 0 = 0 at h1
    push_cast at h1
    linear_combination -h0 + h.s 0 22 23 + h1 / 2
  · intro q h
    have h0 := h.j 0 1 1 26
    unfold jac act at h0
    simp only [sparse] at h0
    change (↑(-1 : ℤ) : K) * q 0 1 10 + (↑(-1 : ℤ) : K) * q 0 1 10 + (↑(0 : ℤ) : K) * q 0 26 0 = 0 at h0
    push_cast at h0
    linear_combination -h0 / 2
  · intro q h
    have h0 := h.j 0 0 1 26
    unfold jac act at h0
    simp only [sparse] at h0
    change (↑(-1 : ℤ) : K) * q 0 0 10 + (↑(1 : ℤ) : K) * q 0 1 15 + (↑(0 : ℤ) : K) * q 0 26 0 = 0 at h0
    push_cast at h0
    linear_combination h0 + selfV 0 10 q h
  · intro q h
    have h0 := h.j 0 0 1 22
    unfold jac act at h0
    simp only [sparse] at h0
    change (↑(0 : ℤ) : K) * q 0 0 0 + (↑(1 : ℤ) : K) * q 0 1 20 + (↑(0 : ℤ) : K) * q 0 22 0 = 0 at h0
    push_cast at h0
    linear_combination h0
  · intro q h
    linear_combination h.s 0 15 0 - diagV 15 0 q h
  · intro q h
    have h0 := h.j 0 10 15 26
    unfold jac act at h0
    simp only [sparse] at h0
    change (↑(1 : ℤ) : K) * q 0 10 0 + (↑(-1 : ℤ) : K) * q 0 15 1 + (↑(0 : ℤ) : K) * q 0 26 0 = 0 at h0
    push_cast at h0
    linear_combination -h0 + h.s 0 10 0 - diagV 10 0 q h
  · intro q h
    have h0 := h.j 0 6 15 25
    unfold jac act at h0
    simp only [sparse] at h0
    change (↑(0 : ℤ) : K) * q 0 6 0 + (↑(-1 : ℤ) : K) * q 0 15 5 + (↑(0 : ℤ) : K) * q 0 25 0 = 0 at h0
    push_cast at h0
    linear_combination -h0
  · exact diagV _ _
  · intro q h
    have h0 := h.j 15 0 0 25
    unfold jac act at h0
    simp only [sparse] at h0
    change (↑(-1 : ℤ) : K) * q 15 0 16 + (↑(-1 : ℤ) : K) * q 15 0 16 + (↑(0 : ℤ) : K) * q 15 25 0 = 0 at h0
    push_cast at h0
    linear_combination h.s 0 15 16 + h0 / 2
  · intro q h
    have h0 := h.j 0 0 15 15
    unfold jac act at h0
    simp only [sparse] at h0
    change (↑(0 : ℤ) : K) * q 0 0 0 + (↑(1 : ℤ) : K) * q 0 15 26 + (↑(1 : ℤ) : K) * q 0 15 26 = 0 at h0
    push_cast at h0
    linear_combination h0 / 2

end

abbrev B (K : Type) := U → U → K
abbrev T (K : Type) := U → U → U → U → K
abbrev I := {p : U × U // p.1 < p.2}

def rel (A : B K) :=
  (∀ i j, A i j = A j i) ∧ (∀ s : U, (∑ i, ∑ j, A i j * C i j s) = 0)

def word (a b c t i j k l : U) : K := d a i * d b j * d c k * d t l
def nested (x : U × U × U × U) : T K :=
  let (a,b,c,t) := x
  word a b c t + word a b t c - word a c t b - word a t c b +
    word b c t a + word b t c a - word c t b a - word t c b a

def L (K : Type) [Field K] := Submodule.span K (Set.range (nested (K:=K)))
def J (K : Type) [Field K] := Submodule.span K {x : T K |
  ∃ (A : B K) (u v : U), rel A ∧
    (x = (fun i j k l => A i j * d u k * d v l) ∨
     x = (fun i j k l => d u i * A j k * d v l) ∨
     x = (fun i j k l => d u i * d v j * A k l))}

def pair (s t i j k l : U) : K :=
  C s i j * C t k l - C t i j * C s k l
def br (x : I → K) : T K := ∑ p : I, x p • pair p.val.1 p.val.2

def S (a b i j : U) : K := d a i * d b j + d b i * d a j

def M (a b : U) : B K →ₗ[K] T K where
  toFun A i j k l := d a i * d b j * A k l - d a i * A j k * d b l +
    d b i * A j k * d a l - A i j * d b k * d a l
  map_add' A B := by funext i j k l; simp only [Pi.add_apply]; ring
  map_smul' c A := by funext i j k l; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem mval (a b : U) (A : B K) (i j k l : U) :
    M a b A i j k l = d a i * d b j * A k l - d a i * A j k * d b l +
    d b i * A j k * d a l - A i j * d b k * d a l := rfl

theorem ms (a b c t : U) :
    M a b (S c t) = nested (K:=K) (a,b,c,t) := by
  funext i j k l
  simp only [mval, S, nested, Pi.add_apply, Pi.sub_apply, word]
  ring

theorem mcycle (a b c t : U) :
    M a b (S c t) + M a c (S t b) + M a t (S b c) = (0 : T K) := by
  funext i j k l
  simp only [mval, S, Pi.add_apply, Pi.zero_apply]
  ring

theorem mswap (a b : U) (A : B K) (i j k l : U) :
    M a b A i j k l + M b a A i j k l =
    S a b i j * A k l - A i j * S a b k l := by
  simp only [mval, S]
  ring

theorem flipSum (p : Prop) [Decidable p] (f : U → K) :
    (∑ i, if p then f i else 0) = if p then ∑ i, f i else 0 := by
  split <;> simp_all

theorem msum (s : U) (A : B K) :
    (∑ a, ∑ b, C (K:=K) s a b • M a b A) =
    fun i j k l => C s i j * A k l - A i j * C s k l := by
  funext i j k l
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mval, mul_sub, mul_add,
    sum_sub_distrib, sum_add_distrib, d, ite_mul, mul_ite, zero_mul, mul_zero,
    flipSum, sum_ite_eq', mem_univ, ↓reduceIte, one_mul, mul_one]
  rw [c23 s l k, c23 s l i]
  ring

theorem sumS (s : U) : (∑ a, ∑ b, C (K:=K) s a b • S (K:=K) a b) = (2 : K) • C (K:=K) s := by
  funext i j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, S, d, mul_add, sum_add_distrib,
    mul_ite, mul_zero, flipSum, sum_ite_eq', mem_univ, ↓reduceIte, mul_one]
  rw [c23 s j i, two_mul]

theorem memL [CharZero K] (s t : U) : pair (K:=K) s t ∈ L K := by
  have hh (a b : U) : M a b (C t) ∈ L K := by
    have ht : (2 : K) • M a b (C t) ∈ L K := by
      rw [← map_smul, ← sumS]
      simp only [map_sum, map_smul, ms]
      exact Submodule.sum_mem _ fun _ _ => Submodule.sum_mem _ fun _ _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))
    simpa only [inv_smul_smul₀ (show (2 : K) ≠ 0 by norm_num)] using
      (L K).smul_mem (2 : K)⁻¹ ht
  rw [show pair (K:=K) s t = _ from (msum s (C t)).symm]
  exact Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ =>
    Submodule.smul_mem _ _ (hh a b)

theorem memJ (a b : U) {A : B K} (ha : rel A) : M a b A ∈ J K := by
  exact (J K).sub_mem ((J K).add_mem ((J K).sub_mem
    (Submodule.subset_span (show (fun i j k l => d a i * d b j * A k l) ∈ _ from
      ⟨A,a,b,ha,Or.inr (Or.inr rfl)⟩))
    (Submodule.subset_span (show (fun i j k l => d a i * A j k * d b l) ∈ _ from
      ⟨A,a,b,ha,Or.inr (Or.inl rfl)⟩)))
    (Submodule.subset_span (show (fun i j k l => d b i * A j k * d a l) ∈ _ from
      ⟨A,b,a,ha,Or.inr (Or.inl rfl)⟩)))
    (Submodule.subset_span (show (fun i j k l => A i j * d b k * d a l) ∈ _ from
      ⟨A,b,a,ha,Or.inl rfl⟩))


def dot (A : B K) : B K →ₗ[K] K where
  toFun X := ∑ i, ∑ j, X i j * A i j
  map_add' X Y := by simp [add_mul, sum_add_distrib]
  map_smul' a X := by simp [mul_assoc, mul_sum]

theorem proj (c t : U) :
    rel ((5 : K) • S (K:=K) c t - ∑ s, C (K:=K) s c t • C (K:=K) s) := by
  constructor
  · intro i j
    simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, S, c23 _ j i]
    ring
  intro i
  simp_rw [← cyc i]
  change dot (C i) _ = (0 : K)
  have hs : dot (C i) (S c t) = (2 : K) * C i c t := by
    simp [dot, S, d, add_mul, sum_add_distrib, ite_mul, mul_ite]
    rw [c23 i t c, two_mul]
  have hc (s : U) : dot (C i) (C s) = if s = i then (10 : K) else 0 := gram s i
  simp [map_sum, map_smul, smul_eq_mul, hs, hc, mul_ite]
  ring


def E (t : U) : B K →ₗ[K] T K :=
  ∑ a, ∑ b, C (K:=K) t a b • M (K:=K) a b

theorem Eval (t : U) (A : B K) : E t A =
    fun i j k l => C t i j * A k l - A i j * C t k l := by
  simp only [E, LinearMap.sum_apply, LinearMap.smul_apply, msum]

theorem Erel (t : U) {A : B K} (h : rel A) : E t A ∈ J K := by
  simp only [E, LinearMap.sum_apply, LinearMap.smul_apply]
  exact Submodule.sum_mem _ fun _ _ => Submodule.sum_mem _ fun _ _ =>
    Submodule.smul_mem _ _ (memJ _ _ h)

theorem Es (a b t : U) : E t (S a b) = -(M a b (C t) + M b a (C t) : T K) := by
  funext i j k l
  simp only [Eval, Pi.neg_apply, Pi.add_apply, mswap]
  ring


-- Test the quotient by scalar functionals. The relation proj converts
-- a symmetric pair to a sum of cubic slices. Applying it inside M gives
-- the cyclic relation, and applying it inside E gives skew symmetry.
theorem kill [CharZero K] (f : T K →ₗ[K] K) (fj : ∀ x ∈ J K, f x = 0)
    (fp : ∀ i j, f (pair i j) = 0) : ∀ x ∈ L K, f x = 0 := by
  let q := fun a b t => f (M a b (C t))
  have hm (a b c t : U) : 5 * f (M a b (S c t)) = act (q a) b c t := by
    have h := fj _ (memJ a b (proj c t))
    simp only [map_sub, map_smul, map_sum, smul_eq_mul, sub_eq_zero] at h
    unfold act q
    simp_rw [← cyc _ c t]
    exact h
  have hq : Laws q := by
    constructor
    · intro a b t
      have h := fj _ (Erel t (proj a b))
      have ht (s : U) : E t (C s) = pair (K:=K) t s := Eval _ _
      simp only [map_sub, map_smul, map_sum, Es, ht, map_neg, map_add,
        fp, mul_zero, sum_const_zero, sub_zero, smul_eq_mul] at h
      unfold q
      linear_combination -h / 5
    intro a b c t
    unfold jac
    rw [← hm, ← hm, ← hm, ← mul_add, ← mul_add, ← map_add, ← map_add, mcycle, map_zero, mul_zero]
  suffices L K ≤ LinearMap.ker f from fun _ hx => this hx
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨a,b,c,t⟩,rfl⟩
  change f (nested (a,b,c,t)) = 0
  rw [← ms]
  have h := hm a b c t
  unfold act at h
  simp only [show ∀ s, q a b s = 0 from fun s => allV a b s q hq,
    mul_zero, sum_const_zero] at h
  linear_combination h / 5

def brL : (I → K) →ₗ[K] T K where
  toFun := br
  map_add' x y := by simp [br, add_smul, sum_add_distrib]
  map_smul' a x := by simp [br, smul_sum, smul_smul]

theorem swap (i j : U) : pair (K:=K) i j = -pair j i := by
  funext a b c t
  simp [pair]

theorem singleB (p : I) :
    br (K:=K) (fun r => if r = p then 1 else 0) = pair p.val.1 p.val.2 := by
  simp [br, ite_smul]

theorem existsB [CharZero K] (x : T K) (hx : x ∈ L K) : ∃ z, x - br z ∈ J K := by
  let N := LinearMap.range (brL (K:=K)) ⊔ J K
  have hp (i j : U) : pair i j ∈ N := by
    apply Submodule.mem_sup_left
    have hu (a b : U) (h : a < b) : pair a b ∈ LinearMap.range (brL (K:=K)) :=
      ⟨fun r => if r = (⟨(a,b), h⟩ : I) then 1 else 0, singleB (K:=K) ⟨(a,b), h⟩⟩
    rcases lt_trichotomy i j with h|h|h
    · exact hu i j h
    · subst j
      rw [show pair (K:=K) i i = 0 by funext a b c t; simp [pair]]
      exact Submodule.zero_mem _
    rw [swap]
    exact Submodule.neg_mem _ (hu _ _ h)
  have hn : x ∈ N := by
    apply (Submodule.Quotient.mk_eq_zero N).mp
    apply (Module.forall_dual_apply_eq_zero_iff K _).mp
    intro g
    have h (y : T K) (hy : y ∈ N) : g (N.mkQ y) = 0 := by
      rw [show N.mkQ y = 0 from (Submodule.Quotient.mk_eq_zero N).mpr hy, map_zero]
    exact kill (g.comp N.mkQ) (fun y hy => h y (Submodule.mem_sup_right hy))
      (fun i j => h _ (hp i j)) x hx
  obtain ⟨_, ⟨z,rfl⟩, y, hy, rfl⟩ := Submodule.mem_sup.mp hn
  refine ⟨z, ?_⟩
  change br z + y - br z ∈ J K
  rwa [add_sub_cancel_left]


-- Contract the infinitesimal symmetries of the cubic against two slices.
def G (a b i : U) : B K := ∑ u, C (K:=K) a i u • D (K:=K) b u
def beta (a b i : U) : B K := G a b i - G b a i

def jacL (j k l : U) : B K →ₗ[K] K where
  toFun p := jac p j k l
  map_add' p q := by
    simp only [jac, act, Pi.add_apply, mul_add, sum_add_distrib]
    ring
  map_smul' z p := by
    simp only [jac, act, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_add, mul_sum]
    simp only [mul_left_comm z]

theorem bj (a b i j k l : U) : jac (beta (K:=K) a b i) j k l = 0 := by
  have hj (x y : U) : jacL j k l (D x y) = (0 : K) := DJ x y j k l
  change jacL j k l (beta a b i) = (0 : K)
  simp [beta, G, map_sum, hj]

def H (a b i j s : U) : K := ∑ u, ∑ v, C a i u * (C b j v * C s u v)

theorem Hswap (a b i j s : U) : H (K:=K) a b i j s = H b a j i s := by
  unfold H
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro u _
  rw [c23 s u v]
  ring

theorem Gval (a b i j s : U) :
    G (K:=K) a b i j s =
      3 * H a b i j s - 3 * C a i j * d s b - C a i b * d j s := by
  simp only [G, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, D, mul_sub, sum_sub_distrib]
  have hg (u : U) : C a i u * (3 * ∑ v, C j b v * C s u v : K) =
      3 * ∑ v, C a i u * (C b j v * C s u v) := by
    simp_rw [c12 j b, ← mul_sum]; ring
  simp_rw [hg, ← mul_sum]
  unfold H
  simp [d, mul_ite, ← mul_sum]
  ring_nf

theorem bs (a b i j s : U) :
    beta (K:=K) a b i j s + beta a b j i s =
    -6 * (C a i j * d s b - C b i j * d s a) := by
  simp only [beta, Pi.sub_apply, Gval]
  rw [Hswap a b j, Hswap b a j, c23 a j i, c23 b j i,
    show C (K:=K) a i b = C b i a by rw [c23, c12, c23 b],
    show C (K:=K) a j b = C b j a by rw [c23, c12, c23 b]]
  ring

def W (a b i j k l : U) : K := act (beta a b i) j k l

theorem ws (a b i j k l : U) :
    W (K:=K) a b i j k l + W a b j i k l = -6 * pair a b i j k l := by
  unfold W act
  rw [← sum_add_distrib]
  simp_rw [← mul_add, bs]
  simp [d, mul_sub, mul_ite, sum_sub_distrib, pair, ← cyc a k l, ← cyc b k l]
  ring

theorem wm (a b i j k l : U) :
    W (K:=K) a b i j k l + W a b i k j l = -W a b i l j k := by
  have h := bj (K:=K) a b i j k l
  unfold W act
  unfold jac act at h
  simp_rw [c12 l j] at h
  exact eq_neg_of_add_eq_zero_left h


-- The first two slots of W recover the alternating pair on
-- symmetrization. The middle slots satisfy the cubic cyclic relation.
def phi (a b : U) : T K →ₗ[K] K where
  toFun X := ∑ i, ∑ j, ∑ k, ∑ l, X i j k l * W a b i j k l
  map_add' X Y := by simp [add_mul, sum_add_distrib]
  map_smul' z X := by simp [mul_assoc, mul_sum]

theorem symSum (A X : B K) (h : ∀ i j, A i j = A j i) :
    2 * (∑ i, ∑ j, A i j * X i j) =
    ∑ i, ∑ j, A i j * (X i j + X j i) := by
  simp only [two_mul, mul_add, sum_add_distrib]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [h i j]

theorem ortho {A : B K} (h : rel A) (s : U) :
    (∑ i, ∑ j, A i j * C s i j) = 0 := by
  simp_rw [cyc s]
  exact h.2 s

theorem wrel (a b u v : U) {A : B K} (h : rel A) :
    ∑ i, ∑ j, A i j * W a b u v i j = 0 := by
  unfold W act
  simp only [mul_sum, ← mul_assoc]
  simp_rw [show ∀ i, (∑ j, ∑ s, A i j * C i j s * beta a b u v s) =
      ∑ s, ∑ j, A i j * C i j s * beta a b u v s from fun i => sum_comm] -- exchange contractions
  rw [sum_comm]
  simp_rw [← sum_mul, h.2, zero_mul, sum_const_zero]

variable [CharZero K]

theorem wmid (a b u v : U) {A : B K} (h : rel A) :
    ∑ i, ∑ j, A i j * W a b u i j v = 0 := by
  have he := symSum A (fun i j => W a b u i j v) h.1
  simp only [wm, mul_neg, sum_neg_distrib, wrel a b u v h, neg_zero] at he
  linear_combination he / 2

theorem wfirst (a b u v : U) {A : B K} (h : rel A) :
    ∑ i, ∑ j, A i j * W a b i j u v = 0 := by
  have he := symSum A (fun i j => W a b i j u v) h.1
  simp only [ws, pair, mul_sub, sum_sub_distrib, ← mul_assoc] at he
  have hh (s t : U) :
      (∑ i, ∑ j, A i j * -6 * C s i j * C t u v) = 0 := by
    simp_rw [mul_right_comm (A _ _) (-6 : K), ← sum_mul, ortho h, zero_mul]
  rw [hh, hh, sub_zero] at he
  linear_combination he / 2

theorem phiJ (a b : U) : ∀ x ∈ J K, phi a b x = 0 := by
  suffices J K ≤ LinearMap.ker (phi a b) from fun _ hx => this hx
  apply Submodule.span_le.mpr
  rintro x ⟨A,u,v,ha,hx⟩
  change phi a b x = 0
  rcases hx with rfl|rfl|rfl
  · simpa [phi, d, ite_mul, mul_ite, flipSum] using wfirst a b u v ha
  · simpa [phi, d, ite_mul, mul_ite, flipSum] using wmid a b u v ha
  · simpa [phi, d, ite_mul, mul_ite, flipSum] using wrel a b u v ha


theorem wC (a b s k l : U) :
    ∑ i, ∑ j, C (K:=K) s i j * W a b i j k l =
      -30 * (d s a * C b k l - d s b * C a k l) := by
  have he := symSum (C (K:=K) s) (fun i j => W a b i j k l) (c23 s)
  simp only [ws, pair, mul_sub, sum_sub_distrib, ← mul_assoc] at he
  have hh (u v : U) :
      (∑ i, ∑ j, C (K:=K) s i j * -6 * C u i j * C v k l) =
      (10 * d s u) * -6 * C v k l := by
    simp_rw [mul_right_comm (C s _ _) (-6 : K), ← sum_mul, gram]
    simp [d, mul_ite]
  rw [hh, hh] at he
  linear_combination he / 2

def box (s t : U) : T K := fun i j k l => C s i j * C t k l

theorem block (a b s t : U) :
    phi a b (box s t) =
      (-300 : K) * (d s a * d t b - d s b * d t a) := by
  change (∑ i, ∑ j, ∑ k, ∑ l, C s i j * C t k l * W a b i j k l) = _
  have perm (f : T K) : (∑ i, ∑ j, ∑ k, ∑ l, f i j k l) =
      ∑ k, ∑ l, ∑ i, ∑ j, f i j k l := by
    have mv (g : U → U → U → K) :
        (∑ x, ∑ y, ∑ z, g x y z) = ∑ z, ∑ x, ∑ y, g x y z := by
      simp_rw [show ∀ x, (∑ y, ∑ z, g x y z) = ∑ z, ∑ y, g x y z from fun x => sum_comm]
      exact sum_comm
    rw [mv (fun i j k => ∑ l, f i j k l)]
    exact sum_congr rfl fun k _ => mv (fun i j l => f i j k l)
  rw [perm]
  simp_rw [mul_comm (C s _ _) (C t _ _), mul_assoc, ← mul_sum, wC]
  simp only [mul_sub, sum_sub_distrib]
  have hh (u v : U) : (∑ k, ∑ l, C (K:=K) t k l * (-30 * (d s u * C v k l))) =
      -30 * d s u * (10 * d t v) := by
    have hs (k l : U) : C (K:=K) t k l * (-30 * (d s u * C v k l)) =
        -30 * d s u * (C t k l * C v k l) := by ring
    simp_rw [hs, ← mul_sum, gram]
    simp [d, mul_ite]
  rw [hh, hh]
  ring

theorem phiP (a b s t : U) : phi a b (pair s t) =
    (-600 : K) * (d s a * d t b - d s b * d t a) := by
  have h : pair (K:=K) s t = box s t - box t s := rfl
  rw [h, map_sub, block, block]
  ring

theorem phiB (p : I) (z : I → K) :
    phi p.val.1 p.val.2 (br z) = -600 * z p := by
  unfold br
  rw [map_sum, sum_eq_single p]
  · rcases p with ⟨⟨a,b⟩,h⟩
    change a < b at h
    simp [map_smul, phiP, d, h.ne, h.ne', mul_comm]
  · rintro ⟨⟨s,t⟩,hst⟩ _ hn
    rcases p with ⟨⟨a,b⟩,h⟩
    change a < b at h
    change s < t at hst
    simp only [map_smul, phiP, smul_eq_mul, d]
    split_ifs <;> simp_all
    grind
  · simp

theorem uniqueB (x : T K) (hx : x ∈ L K) : ∃! z, x - br z ∈ J K := by
  obtain ⟨z,hz⟩ := existsB x hx
  refine ⟨z,hz,?_⟩
  intro w hw
  funext p
  have h := phiJ p.val.1 p.val.2 _ ((J K).sub_mem hz hw)
  rw [map_sub, map_sub, map_sub, phiB, phiB] at h
  linear_combination -h / 600


def witness (F : B K) : T K →ₗ[K] K :=
  ∑ p : I, (F p.val.1 p.val.2 / (-600)) • phi p.val.1 p.val.2

theorem wbr (F : B K) (p : I) :
    witness F (pair p.val.1 p.val.2) = F p.val.1 p.val.2 := by
  rw [← singleB p]
  simp [witness, LinearMap.sum_apply, phiB, mul_ite]
  field_simp

theorem iffF (F : B K) :
    (∀ i j, F i j = -F j i) ↔
    ∃ f : T K →ₗ[K] K, (∀ x ∈ J K, f x = 0) ∧
      (∀ i j, f (pair i j) = F i j) ∧
      (∀ g : T K →ₗ[K] K, (∀ x ∈ J K, g x = 0) →
        (∀ i j, g (pair i j) = F i j) → ∀ x ∈ L K, g x = f x) := by
  constructor
  · intro h
    have hj (x : T K) (hx : x ∈ J K) : witness F x = 0 := by
      simp [witness, LinearMap.sum_apply, phiJ _ _ x hx]
    have hp (i j : U) : witness F (pair i j) = F i j := by
      rcases lt_trichotomy i j with hlt|he|hgt
      · simpa only using wbr F ⟨(i,j),hlt⟩
      · subst j
        rw [show pair (K:=K) i i = 0 by funext a b c t; simp [pair], map_zero]
        linear_combination -(h i i) / 2
      rw [swap, map_neg, h i j]
      congr 1
      simpa only using wbr F ⟨(j,i),hgt⟩
    refine ⟨witness F,hj,hp,?_⟩
    intro g gj gp x hx
    apply sub_eq_zero.mp
    exact kill (g - witness F) (fun y hy => by simp [gj y hy, hj y hy])
      (fun i j => by simp [gp, hp]) x hx
  rintro ⟨f,_,hp,_⟩ i j
  rw [← hp, ← hp, swap i j, map_neg]

omit [CharZero K] in
theorem scale (a : K) (z : I → K) :
    br ((a ^ 2 * a ^ 2) • z) = a ^ 4 • br z := by
  rw [show a ^ 2 * a ^ 2 = a ^ 4 by ring]
  exact map_smul brL _ _

omit [CharZero K] in
theorem fromLists :
    (fun i j k : U =>
      let a := min i (min j k)
      let b := max i (max j k)
      let z := 729*a.val + 27*(i.val+j.val+k.val-a.val-b.val) + b.val
      if z ∈ lo then (1 : K) else if z ∈ hi then -1 else 0) = C := by
  funext i j k
  unfold C
  rw [matchC]
  simp [raw]

end
end OddCubic

open OddCubic

theorem Conjectures.LanglandsBridges.MinusculeOddBracketExteriorSquare : (by
  classical
  exact
    ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K],
      ∀ lo hi : List ℕ,
        lo = [431,483,562,1078,1131,1238,1727,1992,2428,2561,3104,3236,3369,
          3858,3937,4771,4851,5446,6095,6255,7604,7657,8412] →
        hi = [457,536,1025,1290,1780,1833,1966,2402,2587,2667,3156,3262,
          3832,3911,4071,4745,5420,5553,6121,6902,6955,9114] →
      let U := Fin 27
      let B := U → U → K
      let T := U → U → U → U → K
      let C := fun i j k : U =>
        let a := min i (min j k)
        let b := max i (max j k)
        let z := 729*a.val + 27*(i.val+j.val+k.val-a.val-b.val) + b.val
        if z ∈ lo then (1 : K) else if z ∈ hi then -1 else 0
      let rel := fun (A : B) =>
        (∀ i j, A i j = A j i) ∧ (∀ s : U, (∑ i, ∑ j, A i j * C i j s) = 0)
      let atom := fun (i j : U) => if i = j then (1 : K) else 0
      let word := fun (a b c d i j k l : U) =>
        atom a i * atom b j * atom c k * atom d l
      let nested := fun t : U × U × U × U =>
        let (a,b,c,d) := t
        word a b c d + word a b d c - word a c d b - word a d c b +
          word b c d a + word b d c a - word c d b a - word d c b a
      let L := Submodule.span K (Set.range nested)
      let J := Submodule.span K {x : T |
        ∃ (A : B) (u v : U), rel A ∧
          (x = (fun i j k l => A i j * atom u k * atom v l) ∨
           x = (fun i j k l => atom u i * A j k * atom v l) ∨
           x = (fun i j k l => atom u i * atom v j * A k l))}
      let pair := fun (s t i j k l : U) =>
        C s i j * C t k l - C t i j * C s k l
      let I := {p : U × U // p.1 < p.2}
      let br := fun (x : I → K) => ∑ p : I, x p • pair p.val.1 p.val.2
      (∀ (s : U), ∀ t : U,
        (∑ i, ∑ j, C s i j * C t i j) = if s = t then 10 else 0) ∧
      (∀ (s t : U), pair s t ∈ L) ∧
      (∀ x : T, (x ∈ L → ∃! z : I → K, x - br z ∈ J)) ∧
      (∀ F : B,
        ((∀ i j, F i j = -F j i) ↔
          (∃ f : T →ₗ[K] K, (∀ x ∈ J, f x = 0) ∧
            (∀ i j, f (pair i j) = F i j) ∧
            (∀ g : T →ₗ[K] K, (∀ x ∈ J, g x = 0) →
              (∀ i j, g (pair i j) = F i j) → ∀ x ∈ L, g x = f x)))) ∧
      (∀ (a : K) (z : I → K), br ((a ^ 2 * a ^ 2) • z) = a ^ 4 • br z)) := by
  intro K inst ch ac l h hl hh
  subst l h
  intro U B T C0
  have hC : C0 = OddCubic.C (K:=K) := fromLists
  rw [hC]
  exact ⟨gram, memL, uniqueB, iffF, scale⟩
