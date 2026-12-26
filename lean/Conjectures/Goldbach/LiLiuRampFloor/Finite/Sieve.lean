/-!
A lightweight copy of the numerical operations in Kernel2, RampBlock
and RampBlockPacked. The real-valued bridge identifies the operations
for arbitrary arguments. Only the data-dependent reductions use this file.
-/

namespace CentralRamp.Kernel2.Calc
noncomputable section

/-! Odd sieve and packed histograms. -/

def lowBits (n : Nat) : Nat := (1 <<< n) - 1

def seed : Nat :=
  0x822902002484590424080130100020c14882402d20410490014000d040a40a29140128040a0c94186512422194032010120100100c061061020004a44268121008801904800841028224148929860004a2020c90116802186030014084c309064040208805321a0110002114030024004424990912486084c90804522c004208861104309204a44028024001020a00901865328244908a0004d00484520436980800084524002982c02c801348348924000a04204901904005a0104422812000926094022080c32920584896084810484000814196800880530082090932c04024880906002d20430092900c10480424430800112186430c32100100d025808260901300264b0400802832ca0114086810c02502190024884520582024894810c20c26584822006d10100480c061828329260008360045120a41a00101840128241140a2180032502084490880522502034c108144309a25a48b0810510182004ca2100800522094092094d204a6400c14916022c044a0020110d301821b0484086122d22400c06012410da40808821069009244304340069004265940a28948220825b0826896810804490000982d32c02104c94112422180124496804c309865048928125108a00b40b4086c304205148a48844225064b08349921324240304a2882d129861144a48961205a0434c92196820d864a4c32816d129a64b4cb6e

def rootIndices (r : Nat) : List Nat :=
  (List.range r).filter (fun t => seed.testBit t)

def marks (d n : Nat) : Nat := lowBits (d*n) / lowBits d

def stripe (w d a : Nat) : Nat :=
  marks d (w / d + 2) >>> (a % d)

def removeMultiples (u w : Nat) : List Nat → Nat
  | [] => lowBits w
  | t :: ts => removeMultiples u w ts &&& (lowBits w ^^^ stripe w (2*t+1) (u+t+1))

def sieve (r u w : Nat) : Nat :=
  removeMultiples u w (rootIndices r)

def evenMask (b n : Nat) : Nat := lowBits b * marks (2*b) n

def moveOdd (b n d z : Nat) : Nat :=
  let lo := z &&& evenMask b n
  lo + ((z - lo) <<< (b*d))

def compress (d b n z : Nat) : Nat → Nat
  | 0 => z
  | k+1 =>
    compress d (2*b) ((n+(d+1)/2+1)/2) (moveOdd b n d z) k

def rawHistogram (k s u w d : Nat) : Nat :=
  let h := u % d
  compress d 1 ((w+h+1)/2) ((s &&& lowBits w) <<< h) k

def histogram (k s u w d : Nat) : Nat :=
  rawHistogram k s u w d % lowBits (2^k*d)

def residue (k i : Nat) : Nat := 2*(2^k*i)+1

def fieldAt (b z i : Nat) : Nat := (z >>> (b*i)) &&& lowBits b

/-! Integer bounds from GmUnsmoothPsiApAux and the dyadic bin weights. -/

def logLo (n : Nat) : Nat :=
  if n ≤ 1 then 0 else
  let k := Nat.log2 n
  let p := 2 ^ k
  let A := n - p
  let B := n + p
  let S := 1000000
  k * 693147 + (2 * S * A) / B + (2 * S * A ^ 3) / (3 * B ^ 3) +
    (2 * S * A ^ 5) / (5 * B ^ 5) + (2 * S * A ^ 7) / (7 * B ^ 7)

def logHi (n : Nat) : Nat :=
  if n ≤ 1 then 0 else
  let k := Nat.log2 n
  let p := 2 ^ k
  let A := n - p
  let B := n + p
  let S := 1000000
  k * 693148 + (2 * S * A + B - 1) / B + (2 * S * A ^ 3 + 3 * B ^ 3 - 1) / (3 * B ^ 3) +
    (2 * S * A ^ 5 + 5 * B ^ 5 - 1) / (5 * B ^ 5) +
    (2 * S * A ^ 7 + 7 * B ^ 7 - 1) / (7 * B ^ 7) +
    (S * A ^ 9 + 4 * B ^ 9 - 1) / (4 * B ^ 9)

def roundedUp (n k : Nat) : Nat :=
  if n % 2^k = 0 then n / 2^k else n / 2^k + 1

def liteLo (b n : Nat) : Nat :=
  let k := n.log2 - b
  logLo (n / 2^k) + k * logLo 2

def liteHi (b n : Nat) : Nat :=
  let k := n.log2 - b
  logHi (roundedUp n k) + k * logHi 2

def binWeight (b u w c : Nat) : Nat × Nat :=
  (c * liteLo b (2*u+1), c * liteHi b (2*(u+w)-1))

def guardBit (k : Nat) : Nat := 2^(2^k-1)

def words (b k s u d : Nat) : List Nat → Nat × Nat
  | [] => (0, 0)
  | w :: ws =>
    let z := binWeight b u w (histogram k s u w d)
    let rest := words b k (s >>> w) (u+w) d ws
    (z.1 + rest.1, z.2 + rest.2)

def budget (b u : Nat) : List Nat → Nat
  | [] => 0
  | w :: ws =>
    w * max (liteLo b (2*u+1)) (liteHi b (2*(u+w)-1)) + budget b (u+w) ws

def safeWidth (b k u : Nat) (ws : List Nat) : Prop :=
  ws.sum + 1 < 2^(2^k) ∧ budget b u ws < guardBit k

instance (b k u : Nat) (ws : List Nat) : Decidable (safeWidth b k u ws) := by
  unfold safeWidth
  infer_instance

def unitGuard (k d i : Nat) : Nat :=
  if Nat.gcd (residue k i) d = 1 then guardBit k else 0

def unitGuards (k d : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0
    (fun i z => z + (unitGuard k d i <<< (2^k*i))) d

def flags (k d z t : Nat) : Nat :=
  (z + t * marks (2^k) d) &&& unitGuards k d

def certMin (k d z i : Nat) : Prop :=
  i < d ∧ (residue k i).Coprime d ∧
    flags k d z (guardBit k - fieldAt (2^k) z i) = unitGuards k d

def certMax (k d z i : Nat) : Prop :=
  i < d ∧ (residue k i).Coprime d ∧
    flags k d z (guardBit k - 1 - fieldAt (2^k) z i) = 0

instance (k d z i : Nat) : Decidable (certMin k d z i) := by
  unfold certMin
  infer_instance

instance (k d z i : Nat) : Decidable (certMax k d z i) := by
  unfold certMax
  infer_instance

/-! Signed tables and prime compensation from CentralRamp.Block. -/

def positiveMask : Nat :=
  0x2200002882a22aa88082828aa8a22002a000820200288a2a08a00080808a888a00202a0a82a2aa0028880280002a2080a808a20080008880a2208202088a088200a220228a20080a2000a08088002a08882a22808880a2202080a22088a82a280a80082000a2080080020a0a82020828282a080a88222222202a00028a0200802a8880a80220820080028828a8022a88880000a08228028002aa22a000a8200028802a02208888000a8a020220288008a00208002

def negativeMask : Nat :=
  0x8a288802808000202082020000808280a8a28a0aa002080220a8a0a22202020a2028080280000a08222282a8a00022a00a208280a8a2222088820a80220822820088888200aa2000aa20008028a00a202808022202a080a8208088222008082202a828aa00880aa2828a08020a0a280820000a0020880888800aa282088aa0280202a022882080a22a020800228800202a22a082880282a8800800aa802820a820a00a0880022aa20208828828208a20a08a28a8

def primeMask : Nat :=
  0x8228800200800020208200000000828008a20a08a00008020020a08220020208200808028000020820208228800020a00a00828028220020808208800208220200808800008a20008a20008028a00a00200800220220808820808020200808220028208a00800a20828208020a08200820000a00208808808008a20208828028020220208820808228020800228800200a20a08208028228800800a28028208820a00a08800228a20208828828208a20a08a28a8

def tally (n : Nat) (f : Nat → Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun i acc => acc + f i) n

def masked (mask K : Nat) (f : Nat → Nat) : Nat :=
  tally (K+1) (fun i => if mask.testBit i then f i else 0)

def charge (K : Nat) (P : Nat → Nat) (q : Nat) : Nat :=
  tally (K/q+1) fun i =>
    let d := q*i
    if positiveMask.testBit d then P d else 0

def paid (K : Nat) (P M : Nat → Nat) (d : Nat) : Nat :=
  if primeMask.testBit d then max (M d) (charge K P d) else M d

def S : Nat := 1000000

structure Logs where
  lo : Nat → Nat
  hi : Nat → Nat

structure Extrema where
  lower : Nat → Nat
  upper : Nat → Nat

def credit (L : Logs) (T : Extrema) (A d : Nat) : Nat :=
  if d^3 ≤ A then (L.lo A - 3 * L.hi d) * T.lower d else 0

def debit (L : Logs) (T : Extrema) (B d : Nat) : Nat :=
  (L.hi B - 3 * L.lo d) * T.upper d

def check (L : Logs) (A B K : Nat) (T : Extrema) : Bool :=
  decide (128 ≤ A ∧ A ≤ B ∧ K ≤ 1442 ∧ K^3 ≤ B ∧ B < (K+1)^3) &&
  decide (B * S^2 + masked negativeMask K (paid K (credit L T A) (debit L T B)) ≤
    masked positiveMask K (credit L T A))

def left (X : Nat) := (X+2)/6
def right (X : Nat) := (2*X+3)/6

def dyadic (bits : Nat) : Logs := ⟨liteLo bits, liteHi bits⟩

def indexAt (code d : Nat) : Nat := (code >>> (11 * (d/2))) &&& 2047

structure Shared where
  start : Nat
  width : Nat
  bits : Nat

def Shared.valid (G : Shared) (r : Nat) : Prop :=
  r ≤ 4096 ∧ 1 ≤ G.start ∧ r ≤ G.start ∧ 2 * (G.start + G.width) ≤ (2*r+1)^2 ∧
  sieve r G.start G.width = G.bits

instance (G : Shared) (r : Nat) : Decidable (G.valid r) := by
  unfold Shared.valid
  infer_instance

structure BinWindow where
  bits : Nat
  start : Nat
  widths : List Nat

def BinWindow.lowWord (T : BinWindow) (b k d : Nat) : Nat :=
  (words b k T.bits T.start d T.widths).1

def BinWindow.highWord (T : BinWindow) (b k d : Nat) : Nat :=
  (words b k T.bits T.start d T.widths).2

structure Packed where
  A : Nat
  B : Nat
  K : Nat
  inner : List Nat
  outer : List Nat
  code : Nat
  bits : Nat

namespace Packed

def ofCore (A B K : Nat) (ws : List Nat) (code bits : Nat) : Packed :=
  ⟨A, B, K, ws, (left B - left A) :: (ws ++ [right B - right A]), code, bits⟩

def windowAt (G : Shared) (u : Nat) (ws : List Nat) : BinWindow :=
  ⟨G.bits >>> (u-G.start), u, ws⟩

def inside (b : Packed) (G : Shared) := windowAt G (left b.B) b.inner
def outside (b : Packed) (G : Shared) := windowAt G (left b.A) b.outer

def extrema (b : Packed) (G : Shared) : Extrema where
  lower d := fieldAt (2^6) ((b.inside G).lowWord b.bits 6 d) (indexAt b.code d)
  upper d := fieldAt (2^6) ((b.outside G).highWord b.bits 6 d) (indexAt b.code d)

def layout (b : Packed) (G : Shared) : Prop :=
  G.start ≤ left b.A ∧ right b.B ≤ G.start + G.width ∧
  left b.B + b.inner.sum = right b.A ∧ left b.A + b.outer.sum = right b.B ∧
  safeWidth b.bits 6 (left b.B) b.inner ∧ safeWidth b.bits 6 (left b.A) b.outer

instance (b : Packed) (G : Shared) : Decidable (b.layout G) := by
  unfold layout
  infer_instance

def lane (b : Packed) (G : Shared) (d : Nat) : Prop :=
  (positiveMask.testBit d = true → d^3 ≤ b.A →
    certMin 6 d ((b.inside G).lowWord b.bits 6 d) (indexAt b.code d)) ∧
  (negativeMask.testBit d = true →
    certMax 6 d ((b.outside G).highWord b.bits 6 d) (indexAt b.code d))

instance (b : Packed) (G : Shared) (d : Nat) : Decidable (b.lane G d) := by
  unfold lane
  infer_instance

def accepts (b : Packed) (G : Shared) : Prop :=
  b.layout G ∧ (∀ d < b.K+1, b.lane G d) ∧
  check (dyadic b.bits) b.A b.B b.K (b.extrema G) = true

instance (b : Packed) (G : Shared) : Decidable (b.accepts G) := by
  unfold accepts
  infer_instance

end Packed

/-! Compose an arbitrary number of checked blocks without importing the
real-valued target. The bridge instantiates F and proves the two premises. -/

def Span (F : Nat → Prop) (A B : Nat) : Prop :=
  ∀ X : Nat, A ≤ X → X ≤ B → X % 2 = 0 → F X

def Rule (F : Nat → Prop) : Prop :=
  ∀ (G : Shared) (r : Nat) (b : Packed), G.valid r → b.accepts G → Span F b.A b.B

def Proved (B : Nat) : Prop :=
  ∀ F : Nat → Prop, Span F 128 10000 → Rule F → Span F 128 B

theorem proved10000 : Proved 10000 := fun _ h _ => h

theorem extend {B r : Nat} {G : Shared} {b : Packed}
    (prev : Proved B) (hg : G.valid r) (hb : b.accepts G)
    (hadj : B % 2 = 0 ∧ b.A ≤ B + 2) : Proved b.B := by
  intro F start step X hl hu he
  by_cases h : X ≤ B
  · exact prev F start step X hl h he
  · exact step G r b hg hb X (by omega) hu he

end
end CentralRamp.Kernel2.Calc
