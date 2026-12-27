import Mathlib
import Conjectures.CenterManuscripts.PlaneMazurBound.Engine
import Conjectures.CenterManuscripts.MazurElevenModel
import Conjectures.CenterManuscripts.PlaneMazurBound.Level19

section X019Cert

/-!
Order 19. Integer witnesses for the quotient, the diamond at 2 and the
noncuspidal fibre. Tables are in ascending powers of s and then r. They can
be reconstructed by scripts/X019Certificates.py. Polynomial identities
are checked using Plane17.Bi from goldbach-proofs at
c5da554a9fe50e81035c99b22e0c75c63a87eb54.
-/

noncomputable section
namespace X019

abbrev L := AlgebraicClosure ℚ

def A (r s : L) := r*s - 2*s + 1
def B (r s : L) := r*s^2 - r*s + r - s^2
def C (r s : L) := r + s^2 - 3*s + 1
def J (r s : L) := r^2*s^2 - 4*r*s^2 + 3*r*s - r + s^3
def H (r s : L) := r*s^2*(r-1)*A r s*C r s^3 - J r s*B r s^3
def D (r s : L) := (r-s)^2*A r s*B r s^2

def scale (r s : L) := s*(1-r)
def bTwo (r s : L) := (1-r-r*s)^2 - 4*scale r s
def bFour (r s : L) := r*s*(1-r-r*s)
def bSix (r s : L) := r^2*s^2
def cFour (r s : L) := bTwo r s^2 - 24*bFour r s*scale r s
def disc (r s : L) :=
  bTwo r s^2*bSix r s - 8*bFour r s^3 - 27*bSix r s^2*scale r s +
    9*bTwo r s*bFour r s*bSix r s

open Plane17
open Plane17.Bi (body row split)

private def ev (r s : L) : Bi → L
  | .num n => n
  | .u => r
  | .v => s
  | .hor f g => ev r s f + r * ev r s g
  | .ver f g => ev r s f + s * ev r s g
  | .add f g => ev r s f + ev r s g
  | .mul f g => ev r s f * ev r s g
  | .neg f => -ev r s f

private lemma ev_split (r s : L) (p : Bi) :
    ev r s p = (split r s p).1 - (split r s p).2 := by
  induction p <;> simp [ev, split, *] <;> ring

/-- A polynomial identity on all pairs of rationals also holds on the geometric chart. -/
private lemma extend_zero (p : Bi) (h : ∀ a b : ℚ, Bi.value a b p = 0)
    (r s : L) : ev r s p = 0 := by
  let u : MvPolynomial Bool ℚ := MvPolynomial.X false
  let v : MvPolynomial Bool ℚ := MvPolynomial.X true
  have hp : (split u v p).1 = (split u v p).2 := by
    refine MvPolynomial.funext fun a => ?_
    have e := Bi.map_split (MvPolynomial.eval a) u v p
    have eu : MvPolynomial.eval a u = a false := by simp [u]
    have ev' : MvPolynomial.eval a v = a true := by simp [v]
    rw [eu, ev'] at e
    have ha := h (a false) (a true)
    rw [Bi.value_eq, sub_eq_zero] at ha
    exact (congrArg Prod.fst e).trans (ha.trans (congrArg Prod.snd e).symm)
  let φ := MvPolynomial.eval₂Hom (algebraMap ℚ L) (fun b : Bool => if b then s else r)
  have e := Bi.map_split φ u v p
  have eu : φ u = r := by simp [φ, u]
  have ev' : φ v = s := by simp [φ, v]
  rw [eu, ev'] at e
  rw [ev_split, ← e, hp]
  exact sub_self _

private lemma certify (p : Bi) (a b : ℕ)
    (ha : (split 1 1 p).1 + (split 1 1 p).2 < a)
    (hb : (split a 1 p).1 + (split a 1 p).2 < b)
    (he : (split a b p).1 = (split a b p).2) (r s : L) : ev r s p = 0 :=
  extend_zero p (Bi.certify p a b ha hb he) r s

private def bp (f : Bi) : ℕ → Bi
  | 0 => .num 1
  | n+1 => .mul (bp f n) f

local instance : Add Bi := ⟨Bi.add⟩
local instance : Mul Bi := ⟨Bi.mul⟩
local instance : Sub Bi := ⟨fun f g => Bi.add f (Bi.neg g)⟩
local instance : Pow Bi ℕ := ⟨bp⟩

@[local simp] private lemma ev_add (r s : L) (f g : Bi) : ev r s (f+g) = ev r s f + ev r s g := rfl
@[local simp] private lemma ev_mul (r s : L) (f g : Bi) : ev r s (f*g) = ev r s f * ev r s g := rfl
@[local simp] private lemma ev_sub (r s : L) (f g : Bi) : ev r s (f-g) = ev r s f - ev r s g :=
  (sub_eq_add_neg _ _).symm
@[local simp] private lemma ev_num (r s : L) (n : ℕ) : ev r s (Bi.num n) = (n : L) := rfl
@[local simp] private lemma ev_u (r s : L) : ev r s Bi.u = r := rfl
@[local simp] private lemma ev_v (r s : L) : ev r s Bi.v = s := rfl
@[local simp] private lemma ev_pow (r s : L) (f : Bi) (n : ℕ) : ev r s (f^n) = ev r s f ^ n := by
  change ev r s (bp f n) = _
  induction n with
  | zero => rw [bp, ev_num, Nat.cast_one, pow_zero]
  | succ n ih =>
    change ev r s (bp f n) * ev r s f = _
    rw [ih, pow_succ]

/- Homogeneous evaluation gives a common denominator on the diamond chart. -/
private def signed (k : ℤ) : Bi :=
  if 0 ≤ k then .num k.natAbs else .neg (.num k.natAbs)

private lemma ev_signed (r s x y : L) (k : ℤ) :
    ev r s (signed k) = ev x y (signed k) := by
  unfold signed
  split <;> rfl

private def liftRow (a b : Bi) : ℕ → List ℤ → Bi
  | _, [] => .num 0
  | i, k :: ks => signed k * b^i + a * liftRow a b (i-1) ks

private def liftBody (a b c d : Bi) (i : ℕ) : ℕ → List (List ℤ) → Bi
  | _, [] => .num 0
  | j, ks :: ts => liftRow a b i ks * d^j + c * liftBody a b c d i (j-1) ts

private lemma ev_liftRow {r s x : L} (y : L) {a b : Bi} (ha : ev r s a = x*ev r s b)
    (i : ℕ) (ks : List ℤ) (hi : ks.length ≤ i+1) :
    ev r s (liftRow a b i ks) = ev x y (row ks) * ev r s b ^ i := by
  induction ks generalizing i with
  | nil => simp [liftRow, row]
  | cons k ks ih =>
    have e : ev x y (row (k :: ks)) = ev x y (signed k) + x*ev x y (row ks) := rfl
    rw [liftRow, ev_add, ev_mul, ev_mul, ev_pow, ha, e, ev_signed r s x y]
    cases i with
    | zero =>
      have hk : ks = [] := by simpa using hi
      subst ks
      simp [liftRow, row]
    | succ i =>
      simp only [Nat.succ_sub_one]
      rw [ih i (by simp only [List.length_cons] at hi; omega), pow_succ]
      ring

private lemma ev_liftBody {r s x y : L} {a b c d : Bi} (ha : ev r s a = x*ev r s b)
    (hc : ev r s c = y*ev r s d) (i j : ℕ) (ts : List (List ℤ))
    (hi : ∀ ks ∈ ts, ks.length ≤ i+1) (hj : ts.length ≤ j+1) :
    ev r s (liftBody a b c d i j ts) = ev x y (body ts) * ev r s b^i * ev r s d^j := by
  induction ts generalizing j with
  | nil => simp [liftBody, body]
  | cons ks ts ih =>
    have e : ev x y (body (ks :: ts)) = ev x y (row ks) + y*ev x y (body ts) := rfl
    rw [liftBody, ev_add, ev_mul, ev_mul, ev_pow, hc, e,
      ev_liftRow y ha i ks (hi ks (by simp))]
    cases j with
    | zero =>
      have ht : ts = [] := by simpa using hj
      subst ts
      simp [liftBody, body]
    | succ j =>
      simp only [Nat.succ_sub_one]
      rw [ih j (fun k hk => hi k (List.mem_cons_of_mem _ hk))
        (by simp only [List.length_cons] at hj; omega), pow_succ]
      ring

private def xRows : List (List ℤ) := [
    [0, 0, 0, 1, -6, -1],
    [0, 0, -2, 2, 30, -2],
    [0, 3, 13, -12, -60, 6, 1],
    [0, -26, -49, 41, 93, -24],
    [1, 94, 40, -126, -24, 15],
    [-6, -137, 99, 28, 9, -7],
    [6, 63, -62, -3, 2, 1],
    [5, -32, 36, -11, 1],
    [1, -1]
  ]

private def wRows : List (List ℤ) := [
    [0, 0, 0, -4, 7, 2],
    [0, 2, 8, 18, -58, -3, 2],
    [0, -30, -41, 22, 161, -24, -2],
    [2, 150, -10, -177, -156, 51, -2],
    [-16, -324, 334, 152, 25, -16],
    [46, 284, -568, 184, -74, 13],
    [-53, -20, 197, -102, 40, -6],
    [12, -23, -2, -3],
    [2, -2, 2]
  ]

private def dRows : List (List ℤ) := [
    [0, 0, 0, 0, 1],
    [0, 0, 0, -2, -4, 1],
    [0, 0, 1, 6, 5, -2],
    [0, 0, 0, -7, -6, 3],
    [0, -2, -4, 12, 1, -2],
    [0, 4, 0, -6, 0, 1],
    [1, -2, -3, 6, -2],
    [-2, 5, -4, 1]
  ]

private def curveRows : List (List ℤ) := [
    [0, 0, 0, 0, 0, -4, 24, -12,
      40, -16, 12, 4],
    [0, 0, 0, 0, 8, -20, -336, 16,
      -156, 68, -132, -4],
    [0, 0, 0, -4, 44, 816, 2252, -1084,
      264, 392, 340, -16],
    [0, 0, 0, -124, -1788, -6264, -4228, 7780,
      -3588, -1568, -296, 52, -4],
    [0, 0, 108, 2584, 13640, 14704, -9884, -13284,
      14632, 684, -144, 32],
    [0, 0, -1828, -18244, -40036, 11856, 35036, -8316,
      -20620, 4100, -556, 4],
    [0, 116, 12912, 59280, 29728, -91612, 1820, 33868,
      3884, -2200, 480, -12],
    [0, -1476, -47064, -84888, 78876, 93856, -86584, 3688,
      -2484, 668, -168],
    [36, 7244, 94196, 6744, -155824, 45068, 48708, -19040,
      6256, -1060, 120],
    [-292, -18048, -99012, 124700, 35252, -70324, 10776, 1200,
      -1776, 396, -44],
    [948, 24004, 41444, -127152, 73540, -5276, -2060, 1216,
      -104, -8, 4],
    [-1492, -16140, 5520, 42224, -47496, 21416, -7064, 1524,
      -212, 12],
    [1156, 4916, -9616, 940, 4820, -2640, 828, -144,
      12],
    [-464, -76, 1304, -688, -220, 160, -40, 4],
    [60, -56, -72, 80, -12],
    [-4, 8, -4]
  ]

set_option maxHeartbeats 1000000 in
private def diamondRows : List (List ℤ) := [
    [0, 0, 0, 0, 0, 0, 0, 0,
      0, -1, -1, 1, 0, 0, 1],
    [0, 0, 0, 0, 0, 0, 0, 0,
      2, 39, 22, -37, -2, -3, -21, 0,
      -1, -1],
    [0, 0, 0, 0, 0, 0, 0, -2,
      -72, -702, -147, 658, 26, 30, 221, 4,
      19, 13, -1],
    [0, 0, 0, 0, 0, 0, 2, 68,
      1229, 7815, -962, -7231, 289, 102, -1563, -50,
      -154, -86, 12],
    [0, 0, 0, 0, 0, -1, -69, -1096,
      -13216, -60341, 28220, 53457, -9607, -3763, 8674, 404,
      823, 393, -83],
    [0, 0, 0, 0, 0, 33, 1122, 11005,
      100222, 342205, -292781, -271633, 110265, 30444, -43527, -2868,
      -3113, -1263, 411, -3],
    [0, 0, 0, 0, 2, -502, -11343, -76278,
      -569729, -1469583, 1952885, 901303, -762749, -112529, 205149, 11513,
      6670, 2797, -1489, 36],
    [0, 0, 0, 0, -73, 4635, 79524, 382999,
      2529957, 4841730, -9506392, -1366983, 3591173, 35698, -826838, -884,
      1231, -5090, 3956, -189, 3],
    [0, 0, 0, -1, 1254, -28757, -409754, -1423606,
      -9085228, -12149126, 35710360, -4109395, -11982648, 1766059, 2583467, -233063,
      -54677, 14002, -8180, 572, -18],
    [0, 0, 0, 34, -13516, 124929, 1611092, 3926030,
      27298723, 21918609, -106915302, 37374053, 28033353, -10139011, -5880917, 1316538,
      156642, -51015, 15141, -1229, 61],
    [0, 0, 0, -554, 102731, -381426, -4988531, -7853527,
      -70941220, -20584261, 260237809, -150673497, -40486771, 32924350, 8985004, -4194460,
      -139455, 144945, -28375, 2075, -144, 1],
    [0, 0, 6, 5794, -586447, 791477, 12620395, 10442214,
      163405416, -32266131, -519309379, 427221587, 5261768, -72670177, -6535832, 9154840,
      -401468, -291252, 54812, -3177, 235, -3],
    [0, 0, -191, -43755, 2615459, -1060349, -27451228, -5372450,
      -335996781, 216969124, 843063142, -940495033, 161664475, 109772675, -7512311, -14464204,
      1853206, 398787, -97447, 5422, -324, 5],
    [0, 3, 2884, 253133, -9370565, 1433301, 54383513, -15266743,
      610824946, -640584148, -1073297664, 1662226769, -545806557, -91786248, 30537502, 16560261,
      -3970733, -327633, 140470, -9162, 444, -7],
    [0, -85, -27227, -1154558, 27597799, -6824141, -100737170, 60339303,
      -967899434, 1365519390, 954812649, -2373037178, 1139276941, -43192318, -42894035, -13763180,
      5707721, 62759, -159471, 13025, -589, 9],
    [-5, 1041, 178352, 4187753, -68321428, 34430314, 168220060, -142623019,
      1328233479, -2301731190, -293388493, 2702185327, -1758071175, 301783911, 17916936, 10132179,
      -6296444, 252913, 145497, -15154, 711, -11],
    [148, -7192, -853910, -12011431, 145325837, -118537014, -232941918, 271562267,
      -1585437987, 3171825443, -829465357, -2359866045, 2098217931, -588429053, 49150974, -12309890,
      6158010, -488361, -108487, 14578, -737, 12],
    [-2006, 30465, 3086342, 26784964, -269799981, 303839621, 230009880, -428299434,
      1666215819, -3631578738, 2001842705, 1400270144, -1944391004, 750645657, -125617622, 21558534,
      -6275635, 647181, 63848, -12021, 664, -11],
    [16503, -80154, -8644723, -44942997, 437139286, -622558032, -63347466, 543324921,
      -1574754254, 3490979806, -2704023714, -253593558, 1358835241, -696477958, 163168487, -30530295,
      6737374, -793325, -15729, 8163, -535, 10],
    [-92089, 133559, 19262281, 52341038, -606083518, 1049490120, -346461520, -491589534,
      1367534728, -2865985507, 2681386376, -564710590, -655121805, 476591857, -141703887, 30420634,
      -6396970, 846117, -26337, -3517, 326, -7],
    [368945, -238540, -34999012, -28996315, 693902249, -1452801441, 960507153, 150311250,
      -1050576155, 2064042192, -2117694111, 836120435, 144293005, -233515799, 86494008, -21200226,
      4686141, -695488, 43018, 185, -139, 4],
    [-1095685, 1025591, 52380008, -34605532, -619189127, 1621142391, -1541124410, 437900108,
      580050442, -1308695425, 1397153930, -708923835, 79719213, 72475049, -36225759, 10077295,
      -2458222, 415614, -35250, 1197, 11, -1],
    [2455141, -4165953, -62733166, 121055275, 372467343, -1406527692, 1762015456, -989799382,
      -21914786, 670592561, -787187973, 452196392, -109371519, -6254015, 9482046, -2986763,
      823846, -159694, 15915, -768, 13],
    [-4185086, 11056519, 54083229, -183689478, -52176415, 865274703, -1464750624, 1178318750,
      -415372219, -177927767, 361256376, -237731767, 74602788, -8017368, -1144138, 547383,
      -182341, 41410, -4477, 227, -4],
    [5431888, -19699289, -22490277, 173914179, -176731104, -263295734, 813957687, -904156804,
      536237544, -114885640, -92307744, 95659473, -38553221, 7637488, -774836, 45869,
      17091, -7441, 947, -52, 1],
    [-5338101, 24406180, -16021160, -93549386, 208668137, -97716251, -209111205, 407421876,
      -349397921, 165578366, -28010722, -15408318, 11163271, -3178523, 581914, -100130,
      12455, -458, -27, 2],
    [3924861, -21316797, 36304568, 6460419, -103641842, 142158237, -58092377, -60252274,
      105961768, -76199113, 30357676, -5752509, -123776, 257884, -58218, 13713,
      -2380, 164, -4],
    [-2119147, 13081799, -31219956, 30609956, 7473844, -52007437, 57978663, -27912502,
      -1678875, 10875721, -6951341, 2224420, -406388, 62212, -12258, 1282,
      10, -3],
    [818688, -5548270, 15822317, -23943723, 18575747, -2082362, -10584066, 11388064,
      -5714536, 1248343, 122667, -121113, 19503, -2105, 1015, -174,
      5],
    [-218743, 1582222, -5003795, 9036105, -10130493, 7009705, -2506523, -174300,
      659006, -315870, 71051, -11303, 3945, -1099, 90, 2],
    [38702, -292152, 980866, -1929902, 2464726, -2131460, 1256415, -491653,
      120677, -19536, 4691, -1561, 153, 40, -6],
    [-4277, 33135, -114913, 235463, -316612, 292931, -189696, 85656,
      -26631, 5907, -1199, 281, -48, 3],
    [270, -2125, 7497, -15641, 21409, -20113, 13123, -5837,
      1661, -254, 8, 2],
    [-8, 64, -230, 490, -687, 664, -449, 210,
      -65, 12, -1]
  ]

private def leftRows : List (List ℤ) := [
    [0, -1, 37, -629, 6339, -41530, 223750, -34280898,
      467051119, -2233373833, 3474249732, 7143311349, -27583196544, -66396924856, 661477632331, -2302787182138,
      5133112396355, -8281154932555, 10097593852012, -9427216835156, 6691089346524, -3498701894291, 1236292731961, -208404002855,
      -46726951788, 40447653548, -11000236571, 1022444222, 161919202, -44058011, -244611, 2281224,
      -1486220, 767006, -294004, 85191, -17390, 1926, 115, -88,
      15, -1],
    [0, 27, -975, 16947, -184635, 1327432, 59891837, -669431856,
      2355893430, -2044901699, -2531104085, -23994045050, 143464747230, -105296573224, -1363660448785, 6675639648689,
      -17507911770551, 31680186182797, -42604905020913, 43788986059079, -34599038516999, 20768614448306, -9117776427174, 2628687525122,
      -285753698944, -137890752939, 82078459112, -21565197133, 3222929891, -279303732, 28328123, -13771821,
      9275145, -5340589, 2434636, -881199, 252271, -55997, 9258, -1058,
      72, -2],
    [0, -220, 7087, -116782, 1357291, -110910172, 622240003, -818020442,
      940749762, -23203120713, 120493703181, -243546194410, 37764233579, 730933724489, -589802238187, -4704436520987,
      19334891063580, -41167472900810, 59492713394372, -62627445420826, 48796480507715, -27545511157443, 10295871317452, -1609203771122,
      -741154406682, 623745109062, -222214501557, 44902385965, -4463704457, -5622048, 18622422, 20301820,
      -16810156, 10057539, -4650447, 1675893, -469262, 98676, -14346, 1112,
      29, -15, 1],
    [2, 716, -20756, 333703, -2045675, 592058785, -3307272667, -446065617,
      45683131104, -109350053473, -122700728137, 1116932920450, -2272220475890, 832394787986, 5627420279449, -13138500222398,
      9994018138935, 12531543463081, -46693628195427, 71115339314057, -70541348981959, 49449755845016, -24445878235796, 7791721630665,
      -925427473475, -501005571383, 332493800397, -100230451795, 17940775895, -1912865165, 144882015, -39333125,
      28504210, -18437498, 9359250, -3725916, 1170714, -287071, 53308, -7072,
      597, -24],
    [-12, -698, 14702, -214976, -45967525, -969712144, 8622456052, -18133217874,
      -16867912220, -43522177278, 1487815043532, -7685390832163, 21827788089002, -39804848094182, 45167571376351, -18249518861589,
      -42352307134177, 109490118627000, -146411460109774, 137753044729758, -98659476826141, 55812379427212, -25690709251669, 9964065958557,
      -3378920732593, 1016142125332, -261378790172, 52873140702, -7449684591, 579048894, 13042065, -19976271,
      7840666, -1022476, -926333, 791567, -355020, 109087, -23864, 3603,
      -339, 15],
    [12, -153, 16991, -462795, 159475422, -1106265374, 5813035980, -37889325605,
      164367109390, -242332212541, -1274807216913, 9407777404155, -32859671812349, 78279932992826, -140053876994839, 196412794424130,
      -221215306604433, 203621024197685, -155770503887990, 101015604156518, -56790742103056, 28159976974957, -12287123936280, 4570375276258,
      -1363518016666, 295552403960, -36913973982, -549714816, 1171642699, -247161099, 57725413, -25198778,
      11569773, -4962364, 1981788, -712711, 221824, -56960, 11428, -1666,
      156, -7],
    [10, -81, -188, 240297, 80999925, -1307677780, 10165743729, -59355860077,
      310453117059, -1413444390227, 5218150278002, -15182331936028, 34796985670643, -63222785297397, 91348679118963, -104402686077403,
      92386378604575, -59545372367828, 22217711699278, 3737521291345, -13304858361503, 11690653435767, -6656662859407, 2758574444155,
      -853219694065, 195512127957, -32228210877, 3657199563, -306311987, 52380452, -26558334, 13242138,
      -5356724, 1742019, -462198, 104251, -21899, 4720, -995, 170,
      -19, 1],
    [2, 9, -963, 88571, 13992589, -152207412, 923981175, -5097649690,
      26301683185, -109836864473, 349894991238, -850720433678, 1598347709277, -2337187778906, 2647562362851, -2264426610867,
      1349437270585, -388421313794, -204640903701, 358247628164, -262968524155, 127406764103, -43708554097, 10604018759,
      -1762426401, 202394870, -16692076, -16662393, 30139286, -29572248, 21270212, -12076873,
      5558482, -2091565, 641901, -158799, 30961, -4580, 482, -32,
      1],
    [0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0,
      1, -21, 210, -1330, 5985, -20349, 54264, -116280,
      203490, -293930, 352716, -352716, 293930, -203490, 116280, -54264,
      20349, -5985, 1330, -210, 21, -1]
  ]

private def rightRows : List (List ℤ) := [
    [0, 0, 1, -31, 444, -3706, 19738, -109028,
      33646468, -265281339, 675332267, 312462531, -4593203896, 336435699, 63822335154, -278207185708,
      697366403044, -1227121163799, 1615794352805, -1629948898981, 1263317794075, -741131481055, 315230802036, -86039400800,
      7398400091, 5077951534, -2581544253, 588922587, -70452953, 4285667, -680940, 444638,
      -294336, 164842, -72290, 25106, -6845, 1426, -215, 21,
      -1],
    [0, 2, -85, 1609, -18520, 146664, -860612, 3345095,
      -111588872, 651840263, -255894959, -8108790556, 19781342643, 67008179660, -574593075795, 1989125961943,
      -4507314937792, 7460247054344, -9396067173369, 9132772621479, -6830561389730, 3848271825212, -1543716638382, 369193392452,
      -665094964, -38754985020, 16180856985, -3466242070, 401978154, -24287275, 3985410, -2649018,
      1767803, -989573, 433850, -150651, 41071, -8556, 1290, -126,
      6],
    [0, -22, 734, -13836, 206460, -34786383, 206512226, -280573284,
      -396541155, -969181441, 14367060306, -52997430662, 190785789594, -843271994732, 3163829606524, -8771513347240,
      18087624733259, -28398363042680, 34462421355558, -32456575788227, 23529075943555, -12785919241693, 4864313001210, -1019925890921,
      -89836098330, 155424490239, -58739464399, 12067400279, -1366902728, 83024704, -14598927, 9858273,
      -6566778, 3638310, -1581804, 545214, -147620, 30550, -4576, 444,
      -21],
    [0, 96, -2273, 46441, -234585, 271226389, -1770979712, 2251100461,
      11189041750, -30517333739, -96115788357, 782363299715, -2626886574032, 6317114517059, -12969425289071, 24333843114185,
      -41042187749244, 59178448322446, -69927347320210, 65796851421063, -48047275573206, 26200462239800, -9771700707753, 1751821995100,
      459351305435, -453177979534, 160316468258, -30321535617, 2287396550, 191483779, -25984050, -19357232,
      15312280, -8682617, 3825907, -1313434, 347228, -67133, 8234, -272,
      -102, 18, -1],
    [0, -210, 2492, -71900, -5231211, -733603278, 5241891989, -7916399775,
      -27457395073, 32219379559, 780670797478, -4738470297930, 15206056820989, -33598783937040, 56255251625946, -75793367551235,
      86822759453654, -89077526847708, 84127089077951, -71832084315137, 52615303831925, -31010822384449, 13591104467841, -3743981778646,
      142560037704, 425395722208, -227058412575, 64872239957, -11494836354, 1272635010, -116459627, 35697672,
      -23320410, 13929475, -6728697, 2595649, -797472, 192123, -35129, 4590,
      -381, 15],
    [0, 243, -599, 92560, 18619333, 836982162, -6568643752, 12255360895,
      3678754466, 248075582864, -2742537637568, 13272981495687, -40983109402287, 91028354092060, -153345279294896, 200789306414280,
      -205885159082415, 163869303594604, -97538940921727, 38091920032351, -2910240714581, -9445281745316, 9323282615931, -5641394207300,
      2560868473972, -905429413016, 246104639670, -49241006336, 6739662585, -586903632, 59301164, -26684527,
      15451786, -8159580, 3711411, -1406590, 435871, -107586, 20355, -2771,
      241, -10],
    [0, -153, 2081, -182126, -6804906, -744027432, 7989885038, -45106845519,
      242572149245, -1358165595518, 6370265936072, -22803324079691, 62441589161159, -133673091129966, 228116047581516, -314600395899852,
      353587827888271, -325117203648102, 244446389548833, -149451365622083, 73290702327637, -27958824433848, 7661709781776, -1080384260754,
      -218248379792, 198355362480, -70392314262, 16064224066, -2548792355, 357393845, -107173660, 58563852,
      -30189337, 13329104, -4992104, 1574929, -413909, 88690, -14936, 1856,
      -151, 6],
    [0, 112, -4702, 209253, -11651167, 448157299, -4563985305, 28368782040,
      -149441942799, 714720443023, -2879727803517, 9253102193959, -23437213062899, 47049998809204, -75355463429503, 96403523848607,
      -97630338937457, 75998654795195, -41643727546897, 10422836118880, 7402843789649, -11810592042530, 8951729106411, -4746612884400,
      1899652289870, -583883882653, 136786680848, -23821864890, 3008333909, -329974915, 85855125, -47093169,
      24407928, -10675174, 3899906, -1183514, 295393, -59448, 9324, -1074,
      81, -3],
    [-2, -9, 963, -88571, -13992589, 152207412, -923981175, 5097649690,
      -26301683185, 109836864473, -349894991238, 850720433678, -1598347709277, 2337187778906, -2647562362787, 2264426609443,
      -1349437255450, 388421211579, 204641395856, -358249424729, 262973684869, -127418711447, 43731188872, -10639425924,
      1808299336, -251434991, 59328722, -12365617, -16321346, 27324168, -24830318, 16746199,
      -9033677, 4004060, -1470606, 446638, -110975, 22100, -3407, 383,
      -28, 1]
  ]

private def pA : Bi := Bi.u*Bi.v - Bi.num 2*Bi.v + Bi.num 1
private def pB : Bi := Bi.u*Bi.v^2 - Bi.u*Bi.v + Bi.u - Bi.v^2
private def pC : Bi := Bi.u + Bi.v^2 - Bi.num 3*Bi.v + Bi.num 1
private def pJ : Bi := Bi.u^2*Bi.v^2 - Bi.num 4*Bi.u*Bi.v^2 + Bi.num 3*Bi.u*Bi.v - Bi.u + Bi.v^3
private def pH : Bi := Bi.u*Bi.v^2*(Bi.u-Bi.num 1)*pA*pC^3 - pJ*pB^3

private def pScale : Bi := Bi.v*(Bi.num 1-Bi.u)
private def pTwo : Bi := (Bi.num 1-Bi.u-Bi.u*Bi.v)^2 - Bi.num 4*pScale
private def pFour : Bi := Bi.u*Bi.v*(Bi.num 1-Bi.u-Bi.u*Bi.v)
private def pSix : Bi := Bi.u^2*Bi.v^2
private def pK : Bi := pTwo^2 - Bi.num 24*pFour*pScale
private def pDisc : Bi :=
  pTwo^2*pSix - Bi.num 8*pFour^3 - Bi.num 27*pSix^2*pScale + Bi.num 9*pTwo*pFour*pSix

private def pN := body xRows
private def pW := body wRows
private def pD := body dRows

def N (r s : L) := ev r s pN
def M (r s : L) := ev r s pW

private lemma map_ev (σ : L ≃ₐ[ℚ] L) (r s : L) (f : Bi) :
    σ (ev r s f) = ev (σ r) (σ s) f := by
  induction f <;> simp [ev, *]

theorem map_N (σ : L ≃ₐ[ℚ] L) (r s : L) :
    σ (N r s) = N (σ r) (σ s) := map_ev σ r s pN

theorem map_M (σ : L ≃ₐ[ℚ] L) (r s : L) :
    σ (M r s) = M (σ r) (σ s) := map_ev σ r s pW

@[local simp] private lemma ev_A (r s : L) : ev r s pA = A r s := by simp [pA, A]
@[local simp] private lemma ev_C (r s : L) : ev r s pC = C r s := by simp [pC, C]
@[local simp] private lemma ev_H (r s : L) : ev r s pH = H r s := by
  simp [pH, pJ, pB, H, J, B, ev_A, ev_C]
@[local simp] private lemma ev_scale (r s : L) : ev r s pScale = scale r s := by simp [pScale, scale]
@[local simp] private lemma ev_K (r s : L) : ev r s pK = cFour r s := by
  simp [pK, pTwo, pFour, cFour, bTwo, bFour, ev_scale]
@[local simp] private lemma ev_disc (r s : L) : ev r s pDisc = disc r s := by
  simp [pDisc, pTwo, pFour, pSix, disc, bTwo, bFour, bSix, ev_scale]

set_option maxHeartbeats 1200000 in
@[local simp] private lemma ev_D (r s : L) : ev r s pD = D r s := by
  norm_num [pD, dRows, body, row, ev, D, A, B]
  ring

private def liftTable (ts : List (List ℤ)) :=
  liftBody pA ((Bi.num 1-Bi.v)^3) ((Bi.num 1-Bi.u)*pC) (pA^2) 6 8 ts

private lemma lift_eval {r s x y : L} (hx : x*(1-s)^3 = A r s)
    (hy : y*A r s^2 = (1-r)*C r s) (ts : List (List ℤ))
    (hi : ∀ ks ∈ ts, ks.length ≤ 7) (hj : ts.length ≤ 9) :
    ev r s (liftTable ts) = ev x y (body ts) * ((1-s)^3)^6 * (A r s^2)^8 := by
  have ha : ev r s pA = x * ev r s ((Bi.num 1-Bi.v)^3) := by simpa using hx.symm
  have hc : ev r s ((Bi.num 1-Bi.u)*pC) = y * ev r s (pA^2) := by simpa using hy.symm
  simpa [liftTable] using ev_liftBody ha hc 6 8 ts hi hj

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
private lemma curve_check (r s : L) :
    ev r s (pW^2*pD - (Bi.num 4*pN^3+pD*(Bi.num 8*pN+Bi.num 19*pD)^2) -
      pH * body curveRows) = 0 := by
  apply certify _ (2^56) (2^1500)
  all_goals decide +kernel

theorem curve {r s : L} (h : H r s = 0) :
    M r s^2*D r s = 4*N r s^3 + D r s*(8*N r s + 19*D r s)^2 := by
  simpa [M, N, h, sub_eq_zero] using curve_check r s

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private lemma diamond_check (r s : L) :
    ev r s (liftTable xRows*pD - liftTable dRows*pN - pH * body diamondRows) = 0 := by
  apply certify _ (2^96) (2^3200)
  all_goals decide +kernel

theorem diamond {r s x y : L} (h : H r s = 0) (hs : 1-s ≠ 0) (ha : A r s ≠ 0)
    (hx : x*(1-s)^3 = A r s) (hy : y*A r s^2 = (1-r)*C r s) :
    N x y * D r s = N r s * D x y := by
  have hn := lift_eval hx hy xRows (by decide +kernel) (by decide +kernel)
  have hd := lift_eval hx hy dRows (by decide +kernel) (by decide +kernel)
  change ev r s (liftTable xRows) = N x y * ((1-s)^3)^6 * (A r s^2)^8 at hn
  change ev r s (liftTable dRows) = ev x y pD * ((1-s)^3)^6 * (A r s^2)^8 at hd
  rw [ev_D] at hd
  have e := diamond_check r s
  simp only [ev_sub, ev_mul, hn, hd, ev_D, ev_H, h, zero_mul, sub_zero] at e
  apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 6 (pow_ne_zero 3 hs))
    (pow_ne_zero 8 (pow_ne_zero 2 ha)))
  unfold N
  unfold N at e
  linear_combination e

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private lemma invariant_check (r s : L) :
    ev r s ((Bi.num 1-Bi.u)^20*pDisc*(pK^3 + Bi.num 884736*pScale^3*pDisc) -
      (body leftRows*pH + body rightRows*pN)) = 0 := by
  apply certify _ (2^96) (2^4900)
  all_goals decide +kernel

theorem invariant {r s : L} (h : H r s = 0) (hn : N r s = 0) (hr : 1-r ≠ 0)
    (hd : disc r s ≠ 0) :
    cFour r s^3 + 884736*scale r s^3*disc r s = 0 := by
  unfold N at hn
  have e : (1-r)^20 * disc r s * (cFour r s^3 + 884736*scale r s^3*disc r s) = 0 := by
    simpa [h, hn] using invariant_check r s
  exact (mul_eq_zero.mp e).resolve_left (mul_ne_zero (pow_ne_zero 20 hr) hd)

end X019
end

end X019Cert

section X019

/-!
Order 19: from a stable line to the integral CM value. The geometric
coordinates are built from OrbitStep.chain. The sole arithmetic input
on the quotient curve is Level19.classify from goldbach-proofs at
c5da554a9fe50e81035c99b22e0c75c63a87eb54.
-/

open scoped Classical
open WeierstrassCurve Affine Affine.Point OrbitStep
noncomputable section
namespace X019

abbrev Gal := L ≃ₐ[ℚ] L
abbrev Geom (E : WeierstrassCurve ℚ) := (E.toAffine.baseChange L).Point

/-- The two finite rational points of the quotient in the trace chart. -/
theorem rational_locus (x y : ℚ) :
    y^2 + 8*x*y + 19*y = x^3 ↔ x = 0 ∧ (y = 0 ∨ y = -19) := by
  constructor
  · intro h
    have hx := Level19.classify x y h
    refine ⟨hx, ?_⟩
    rw [hx] at h
    have e : y * (y + 19) = 0 := by linear_combination h
    rcases mul_eq_zero.mp e with h0|h0
    · exact .inl h0
    · exact .inr (by linarith)
  · rintro ⟨rfl, rfl|rfl⟩ <;> norm_num

private structure Chart (r s c : L) : Prop where
  r0 : r ≠ 0
  s0 : s ≠ 0
  r1 : 1-r ≠ 0
  s1 : 1-s ≠ 0
  a0 : A r s ≠ 0
  den_ne : D r s ≠ 0
  coeff : c = s*r^2/(1-r)
  plane : H r s = 0

private lemma step_eq {z : ℕ → L} {c : L} (h : OrbitStep.Chain 19 z c)
    (i : ℕ) (lo : 3 ≤ i) (hi : i ≤ 9) {u : L}
    (e : u * z (i-1) * z i^2 = c * (1-z i)) : z (i+1) = u := by
  apply mul_right_cancel₀ (h.ne (i-1) (by omega) (by omega))
  apply mul_right_cancel₀ (pow_ne_zero 2 (h.ne i (by omega) (by omega)))
  rw [h.step i (by omega) (by omega), e]

set_option maxHeartbeats 2400000 in
private lemma chart {z : ℕ → L} {c : L} (h : OrbitStep.Chain 19 z c) :
    Chart (z 3) (z 4) c ∧
    (1-z 6)*(1-z 4)^2 = A (z 3) (z 4) ∧
    (z 8-1)*A (z 3) (z 4)^2 = (1-z 3)*(z 4-1)*C (z 3) (z 4) := by
  let r := z 3
  let s := z 4
  obtain ⟨hc, e5, e6⟩ := h.chart (by decide)
  change c = s*r^2/(1-r) at hc
  change z 5 = r*(1-s)/((1-r)*s) at e5
  change z 6 = s*(s-r)/(1-s)^2 at e6
  have hr : r ≠ 0 := h.ne 3 (by decide) (by decide)
  have hs : s ≠ 0 := h.ne 4 (by decide) (by decide)
  have hr1 : 1-r ≠ 0 := sub_ne_zero.mpr (h.other 3 (by decide) (by decide)).symm
  have hs1 : 1-s ≠ 0 := sub_ne_zero.mpr (h.other 4 (by decide) (by decide)).symm
  have ht : r-s ≠ 0 := by
    intro he
    apply h.ne 6 (by decide) (by decide)
    rw [e6, sub_eq_zero.mp he, sub_self, mul_zero, zero_div]
  have k6 : 1-z 6 = A r s/(1-s)^2 := by
    rw [e6]
    unfold A
    field_simp
    ring
  have ha : A r s ≠ 0 := by
    intro he
    rw [he, zero_div] at k6
    exact h.other 6 (by decide) (by decide) (sub_eq_zero.mp k6).symm
  have e7 : z 7 = r*(1-s)*A r s/(r-s)^2 := by
    refine step_eq h 6 (by decide) (by decide) ?_
    rw [show (6:ℕ)-1 = 5 by decide, k6, e5, e6, hc]
    field_simp
    ring
  have k7 : 1-z 7 = (r-1)*B r s/(r-s)^2 := by
    rw [e7]
    unfold A B
    field_simp
    ring
  have hb : B r s ≠ 0 := by
    intro he
    rw [he, mul_zero, zero_div] at k7
    exact h.other 7 (by decide) (by decide) (sub_eq_zero.mp k7).symm
  have e8 : z 8 = (r-s)*B r s/A r s^2 := by
    refine step_eq h 7 (by decide) (by decide) ?_
    rw [show (7:ℕ)-1 = 6 by decide, k7, e6, e7, hc]
    field_simp
    ring
  have k8 : 1-z 8 = (r-1)*(s-1)*C r s/A r s^2 := by
    rw [e8]
    field_simp
    unfold A B C
    ring
  have e9 : z 9 = r*s*A r s*C r s/B r s^2 := by
    refine step_eq h 8 (by decide) (by decide) ?_
    rw [show (8:ℕ)-1 = 7 by decide, k8, e7, e8, hc]
    field_simp
    ring
  have k9 : 1-z 9 = -((r-s)*J r s)/B r s^2 := by
    rw [e9]
    field_simp
    unfold A B C J
    ring
  have eq : z 10*z 8*z 9^2 - c*(1-z 9) =
      -(r-s)*s*r^2*H r s/((1-r)*B r s^5) := by
    rw [h.flip 10 9 (by decide), k9, e8, e9, hc]
    unfold H
    field_simp
    ring
  have rel : z 10*z 8*z 9^2 = c*(1-z 9) := h.step 9 (by decide) (by decide)
  rw [rel, sub_self] at eq
  have hh := (div_eq_iff (mul_ne_zero hr1 (pow_ne_zero 5 hb))).mp eq.symm
  rw [zero_mul] at hh
  have hp : H r s = 0 := (mul_eq_zero.mp hh).resolve_left
    (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr ht) hs) (pow_ne_zero 2 hr))
  refine ⟨⟨hr, hs, hr1, hs1, ha, mul_ne_zero (mul_ne_zero (pow_ne_zero 2 ht) ha)
    (pow_ne_zero 2 hb), hc, hp⟩, (eq_div_iff (pow_ne_zero 2 hs1)).mp k6, ?_⟩
  change (z 8-1)*A r s^2 = (1-r)*(s-1)*C r s
  have e := (eq_div_iff (pow_ne_zero 2 ha)).mp k8
  linear_combination -e

private def X {E : Affine L} (P : E.Point) :=
  N (orbit P 3) (orbit P 4) / D (orbit P 3) (orbit P 4)
private def W {E : Affine L} (P : E.Point) :=
  M (orbit P 3) (orbit P 4) / D (orbit P 3) (orbit P 4)

section Quotient
variable {E : Affine L} {P : E.Point}

private lemma params (ho : addOrderOf P = 19) :
    Chart (orbit P 3) (orbit P 4) (den (x P) E / gap P 2 ^ 3) :=
  (chart (chain ho (by decide))).1

private lemma quotient_eq (ho : addOrderOf P = 19) :
    W P ^ 2 = 4*X P^3 + (8*X P + 19)^2 := by
  have h := params ho
  have he := curve h.plane
  unfold W X
  field_simp [h.den_ne]
  linear_combination he

private lemma twice_order (ho : addOrderOf P = 19) : addOrderOf (2 • P) = 19 := by
  rw [addOrderOf_nsmul' P (by norm_num), ho]
  norm_num

private lemma doubled (ho : addOrderOf P = 19) (i : ℕ) :
    orbit (2 • P) i * (orbit P 4 - 1) = orbit P (i*2) - 1 := by
  have ei : ab (2 • P) i = ab P (i*2) := by
    unfold ab
    rw [← mul_nsmul, Nat.mul_comm 2 i]
  have e4 : ab (2 • P) 2 = ab P 4 := by
    simp only [ab, ← mul_nsmul, show (2:ℕ)*2 = 4 by decide]
  have e2 : x (2 • P) = ab P 2 := rfl
  have h0 := away ho 2 le_rfl (by decide)
  have h1 := away (twice_order ho) 2 le_rfl (by decide)
  unfold gap at h0 h1
  rw [e4, e2] at h1
  unfold orbit gap
  rw [e4, ei, e2]
  field_simp [h0, h1]
  ring

private lemma double_X (ho : addOrderOf P = 19) : X (2 • P) = X P := by
  obtain ⟨h, h6, h8⟩ := chart (chain ho (by decide))
  have h' := params (twice_order ho)
  unfold X
  apply (div_eq_div_iff h'.den_ne h.den_ne).mpr
  refine diamond h.plane h.s1 h.a0 ?_ ?_
  · have e := doubled ho 3
    rw [show (3:ℕ)*2 = 6 by decide] at e
    rw [← h6]
    linear_combination -(1-orbit P 4)^2 * e
  · have e := doubled ho 4
    rw [show (4:ℕ)*2 = 8 by decide] at e
    apply mul_right_cancel₀ (sub_ne_zero.mpr (sub_ne_zero.mp h.s1).symm)
    linear_combination A (orbit P 3) (orbit P 4)^2 * e + h8

private lemma powers_X (ho : addOrderOf P = 19) (i : ℕ) :
    addOrderOf ((2^i : ℕ) • P) = 19 ∧ X ((2^i : ℕ) • P) = X P := by
  induction i with
  | zero => simp [ho]
  | succ i ih =>
    rw [pow_succ', mul_smul]
    exact ⟨twice_order ih.1, (double_X ih.1).trans ih.2⟩

private lemma neg_W (P : E.Point) : W (-P) = W P := by
  simp only [W, orbit, gap, ab, smul_neg, x, xRep_neg]

end Quotient

section Descent
variable {E : WeierstrassCurve ℚ}

private def act (E : WeierstrassCurve ℚ) (σ : Gal) : Geom E →+ Geom E :=
  Point.map (W' := E.toAffine) σ.toAlgHom

private lemma map_x (σ : Gal) (P : Geom E) : σ (x P) = x (act E σ P) := by
  cases P with
  | zero => exact map_one σ
  | some => rfl

private lemma map_orbit (σ : Gal) (P : Geom E) (n : ℕ) :
    σ (orbit P n) = orbit (act E σ P) n := by
  simp only [orbit, gap, ab, map_div₀, map_sub, map_x, map_nsmul]

private lemma map_X (σ : Gal) (P : Geom E) : σ (X P) = X (act E σ P) := by
  simp only [X, D, A, B, map_N, map_div₀, map_mul, map_pow, map_add, map_sub, map_one,
    map_ofNat, map_orbit]

private lemma map_W (σ : Gal) (P : Geom E) : σ (W P) = W (act E σ P) := by
  simp only [W, D, A, B, map_M, map_div₀, map_mul, map_pow, map_add, map_sub, map_one,
    map_ofNat, map_orbit]

private lemma units_nineteen : ∀ k : Fin 19, k.val ≠ 0 →
    (∃ i : Fin 18, 2^i.val % 19 = k.val) ∧
    (k.val^9 % 19 = 1 ∨ k.val^9 % 19 = 18) := by decide +kernel

private lemma fixed_coords {P : Geom E} (ho : addOrderOf P = 19)
    (σ : Gal) (hσ : ∃ n : ℕ, act E σ P = n • P) :
    σ (X P) = X P ∧ σ (W P) = W P := by
  obtain ⟨n, hn⟩ := hσ
  have hmod (j : ℕ) : (j % 19) • P = j • P := by
    rw [← ho, mod_addOrderOf_nsmul]
  let k : Fin 19 := ⟨n % 19, Nat.mod_lt _ (by decide)⟩
  have he : act E σ P = k.val • P := hn.trans (hmod n).symm
  have hk : k.val ≠ 0 := by
    intro h
    have hzero : act E σ P = 0 :=
      he.trans ((congrArg (fun j : ℕ => j • P) h).trans (zero_nsmul P))
    have h0 : P = 0 := Point.map_injective (W' := E.toAffine) σ.toAlgHom
      (hzero.trans (map_zero (act E σ)).symm)
    rw [h0, addOrderOf_zero] at ho
    norm_num at ho
  obtain ⟨⟨i, hi⟩, h9⟩ := units_nineteen k hk
  have hx : σ (X P) = X P := by
    rw [map_X, he, ← hi, hmod]
    exact (powers_X ho i.val).2
  refine ⟨hx, ?_⟩
  have hs : σ (W P)^2 = W P^2 := by
    rw [← map_pow, quotient_eq ho]
    simp only [map_add, map_mul, map_pow, map_ofNat, hx]
  have hpow (j : ℕ) : (σ : L → L)^[j] (W P) = W ((k.val^j) • P) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih, map_W, map_nsmul, he, ← mul_nsmul, pow_succ']
  have ht : (σ : L → L)^[9] (W P) = W P := by
    rw [hpow, ← hmod (k.val^9)]
    rcases h9 with h|h
    · rw [h, one_nsmul P]
    · have h18 : (18 : ℕ) • P = -P := by
        rw [eq_neg_iff_add_eq_zero, ← succ_nsmul]
        change (19:ℕ) • P = 0
        rw [← ho, addOrderOf_nsmul_eq_zero]
      rw [h, h18, neg_W]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with e|e
  · exact e
  · rw [e]
    have sign (j : ℕ) : (σ : L → L)^[j] (W P) = (-1 : L)^j * W P := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Function.iterate_succ_apply', ih, map_mul, map_pow, map_neg, map_one, e, pow_succ]
        ring
    rw [sign] at ht
    norm_num at ht
    exact ht

private lemma fixed_scalar {t : L} (h : ∀ σ : Gal, σ t = t) :
    ∃ a : ℚ, algebraMap ℚ L a = t := by
  apply IntermediateField.mem_bot.mp
  rw [← InfiniteGalois.fixedField_bot]
  exact fun σ => h σ

end Descent

private lemma vanishing {E : WeierstrassCurve ℚ} {P : Geom E} (ho : addOrderOf P = 19)
    (hs : ∀ σ : Gal, ∃ n : ℕ, act E σ P = n • P) : N (orbit P 3) (orbit P 4) = 0 := by
  have h (σ : Gal) := fixed_coords ho σ (hs σ)
  obtain ⟨t, ht⟩ := fixed_scalar (fun σ => (h σ).1)
  obtain ⟨w, hw⟩ := fixed_scalar (fun σ => (h σ).2)
  have he : w^2 = 4*t^3 + (8*t + 19)^2 := by
    apply (algebraMap ℚ L).injective
    simp only [map_pow, map_add, map_mul, map_ofNat, ht, hw, quotient_eq ho]
  let y := (w - 8*t - 19)/2
  have hy : y^2 + 8*t*y + 19*y = t^3 := by
    unfold y
    linear_combination he / 4
  have hx := ((rational_locus t y).mp hy).1
  rw [hx, (algebraMap ℚ L).map_zero] at ht
  unfold X at ht
  have e := (div_eq_iff (params ho).den_ne).mp ht.symm
  rwa [zero_mul] at e

/- Translation by the first abscissa, followed by weight scaling by its gap. -/
private def smallFour (r c B : L) := B^2 - 24*(r-c)
private def smallDisc (r c B : L) :=
  B^2*c - 8*(r-c)^3 - 27*c^2 + 9*B*(r-c)*c

private structure Source (r c B j : L) : Prop where
  b : (B+4)*c = (r-c)^2
  nz : smallDisc r c B ≠ 0
  inv : j * smallDisc r c B = smallFour r c B^3

private lemma pair_sum {A : Affine L} {P Q : A.Point} (hp : P ≠ 0) (hq : Q ≠ 0)
    (ha : P + Q ≠ 0) (hs : P - Q ≠ 0) :
    (x (P+Q)+x (P-Q)) * (x P-x Q)^2 =
      2*(x P+x Q)*(x P*x Q) + A.b₂*(x P*x Q) + A.b₄*(x P+x Q) + A.b₆ := by
  obtain ⟨t, _, eq⟩ := sym2x_add_sub_eq_addSubMap_sym2x P Q
  cases P with
  | zero => exact (hp rfl).elim
  | some a b h =>
    cases Q with
    | zero => exact (hq rfl).elim
    | some c d h' =>
      rw [addSubMap_sym2x_some_some h h'] at eq
      have h1 := congrFun eq 1
      have h2 := congrFun eq 2
      simp [sym2x, affine _ ha, affine _ hs] at h1 h2
      simp only [x, xRep_some, Matrix.cons_val_zero]
      rw [← h2]
      linear_combination h1

private lemma third {A : Affine L} {P : A.Point} (ho : addOrderOf P = 19) :
    gap P 3 * gap P 2 ^ 2 =
      (6*x P^2 + A.b₂*x P + A.b₄) * gap P 2 + den (x P) A := by
  have h1 : P ≠ 0 := by
    intro e
    rw [e, addOrderOf_zero] at ho
    norm_num at ho
  have h2 : 2 • P ≠ 0 := nsmul_ne_zero_of_lt_addOrderOf (by decide) (by omega)
  have h3 : 3 • P ≠ 0 := nsmul_ne_zero_of_lt_addOrderOf (by decide) (by omega)
  have ha : 2 • P + P = 3 • P := by rw [← succ_nsmul]
  have hs : 2 • P - P = P := by rw [two_nsmul, add_sub_cancel_right]
  have e := pair_sum h2 h1 (by rw [ha]; exact h3) (by rw [hs]; exact h1)
  rw [ha, hs] at e
  unfold gap ab den
  linear_combination e

set_option maxHeartbeats 2000000 in
private lemma source {A : WeierstrassCurve L} [A.IsElliptic] {P : A.toAffine.Point}
    (ho : addOrderOf P = 19) :
    ∃ B : L, Source (orbit P 3) (den (x P) A.toAffine / gap P 2 ^ 3) B A.j := by
  let a := x P
  let d := gap P 2
  let f := den a A.toAffine
  let g := 6*a^2 + A.b₂*a + A.b₄
  let b := 12*a + A.b₂
  have hd : d ≠ 0 := away ho 2 le_rfl (by decide)
  have td : num a A.toAffine = den a A.toAffine * (a+d) := by
    have e := relation ho 2 le_rfl (by decide)
    have h1 : gap P (2-1) = 0 := by change gap P 1 = 0; simp [gap, ab]
    rw [h1, mul_zero, zero_mul] at e
    dsimp only [a, d, gap]
    linear_combination -e
  unfold num den at td
  have hrel : (b+4*d)*f = g^2 := by
    dsimp only [b, g, f, den]
    linear_combination -4*td - A.b_relation
  have hsmallDisc : b^2*d*f - 8*g^3 - 27*f^2 + 9*b*g*f = A.Δ := by
    dsimp only [b, g, f, den, WeierstrassCurve.Δ]
    linear_combination -(12*a+A.b₂)^2 * td - 6*a*(6*a+A.b₂)*A.b_relation
  have hr : orbit P 3 - f / d^3 = g / d^2 := by
    have he : gap P 3 * d^2 = g*d + f := third ho
    change gap P 3 / d - f / d^3 = g / d^2
    field_simp [hd]
    linear_combination he
  have hc : smallFour (orbit P 3) (f / d^3) (b / d) = A.c₄ / d^2 := by
    unfold smallFour
    rw [hr]
    dsimp only [b, g, WeierstrassCurve.c₄]
    field_simp [hd]
    ring
  have hD : smallDisc (orbit P 3) (f / d^3) (b / d) = A.Δ / d^6 := by
    unfold smallDisc
    rw [hr, ← hsmallDisc]
    field_simp [hd]
  change ∃ B : L, Source (orbit P 3) (f / d^3) B A.j
  refine ⟨b/d, ⟨?_, ?_, ?_⟩⟩
  · rw [hr]
    field_simp [hd]
    linear_combination hrel
  · rw [hD]
    exact div_ne_zero A.isUnit_Δ.ne_zero (pow_ne_zero 6 hd)
  · rw [hc, hD, A.j_eq]
    field_simp [hd, A.isUnit_Δ.ne_zero]

private lemma specialize_j {r s c b j : L} (h : Chart r s c)
    (g : Source r c b j) (hn : N r s = 0) : j = -884736 := by
  have ht : scale r s ≠ 0 := mul_ne_zero h.s0 h.r1
  have h6 : c*scale r s = bSix r s := by
    rw [h.coeff]
    unfold scale bSix
    field_simp [h.r1]
  have h4 : (r-c)*scale r s = bFour r s := by
    rw [sub_mul, h6]
    unfold bFour bSix scale
    ring
  have h2 : b*scale r s = bTwo r s := by
    have h6ne : bSix r s ≠ 0 := mul_ne_zero (pow_ne_zero 2 h.r0) (pow_ne_zero 2 h.s0)
    apply mul_right_cancel₀ h6ne
    calc
      b*scale r s*bSix r s =
          ((r-c)*scale r s)^2 - 4*scale r s*bSix r s := by
        rw [← h6]
        linear_combination scale r s^2 * g.b
      _ = bTwo r s*bSix r s := by
        rw [h4]
        unfold bTwo bFour bSix
        ring
  have hd : disc r s = smallDisc r c b * scale r s^3 := by
    unfold disc smallDisc
    rw [← h2, ← h4, ← h6]
    ring
  have hk : cFour r s = smallFour r c b * scale r s^2 := by
    unfold cFour smallFour
    rw [← h2, ← h4]
    ring
  have hd0 : disc r s ≠ 0 := by
    rw [hd]
    exact mul_ne_zero g.nz (pow_ne_zero 3 ht)
  have e := invariant h.plane hn h.r1 hd0
  rw [hk, hd] at e
  apply mul_right_cancel₀ (mul_ne_zero g.nz (pow_ne_zero 6 ht))
  linear_combination scale r s^6 * g.inv + e

/-- Every rational elliptic curve with a Galois-stable line of order 19 has j = -96³. -/
theorem j_value (E : WeierstrassCurve ℚ) [E.IsElliptic] (P : Geom E)
    (ho : addOrderOf P = 19)
    (hs : ∀ σ : Gal, ∃ k : ℕ, Point.map (W' := E.toAffine) σ.toAlgHom P = k • P) :
    E.j = -884736 := by
  have hn := vanishing (E := E) (P := P) ho hs
  obtain ⟨b, g⟩ := source (A := E.map (algebraMap ℚ L)) (P := P) ho
  have e := specialize_j (params ho) g hn
  rw [WeierstrassCurve.map_j] at e
  apply (algebraMap ℚ L).injective
  simpa only [map_neg, map_ofNat] using e

theorem odd_integrality (E : WeierstrassCurve ℚ) [E.IsElliptic] (P : Geom E)
    (ho : addOrderOf P = 19)
    (hs : ∀ σ : Gal, ∃ k : ℕ, Point.map (W' := E.toAffine) σ.toAlgHom P = k • P) :
    ∀ p : ℕ, p.Prime → 2 < p → ¬ p ∣ E.j.den := by
  intro p hp _
  have hd : E.j.den = 1 := by rw [j_value E P ho hs]; decide
  rw [hd]
  exact hp.not_dvd_one

end X019
end

end X019
