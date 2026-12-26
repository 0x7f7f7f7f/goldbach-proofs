import Conjectures.Goldbach.LiLiuRampFloor.Finite.Sieve

/-!
Lightweight verification of one arbitrarily placed odd-prime tile.
A tile may consist of several adjacent sieve pages. Its candidate extrema
and their attained values are checked in separate modulus intervals.
-/

namespace CentralRamp.Kernel2.Calc
noncomputable section

/-- The mask is certified separately. A initial segment of 22361 bits covers the six
octaves in the 128-leaf schedule from the finite group. -/
def rootMask : Nat := 0x860a0012910d00022020496082522000500010004c204800000041969100040b04220800328841808241065004a0530884010030020400000116d00900014802004430120584834000c00402090012102022c800000021900220840040809041008804040840028304024204209109120060000a4184400520480890884d12420130002004130400400422812d225001a4824084122022430010082c105261040220004121840200b4080c10d240808948808320005100121801108000904229025325020004a01920208204200060864004844000201049021a44304b0104c205000140128809201004104248009028205904a4102022882000434000000c201048900808308224a08200168000200148800000124004148040141121801a0824800800c805004a20101100040a44909864008821104048848008a20008a0800412084010ca0000422802104086880c025044000021961108840340240929108000b00a00101209004340820124209040208808061121a2404c060840321001940800004000065808000101200805940a0910400c820144908140009000204048800205a00a4800002110884480806080c00020004026000912102080c269061104a45200809008104021340301160005004200901844208020240108005108064240240028329060848108104101a60904201141224804244008828228841a0014096120100000484010c009224044821041100a0010812006102124004016890912080420830084820c801340020920300000048000001025805000969060200041840a09104021020a48021821200240100020944104a21304260028000040304200901024801b0020800402c221100848920300804a0c800049009860a0c10084402004190810890d02126400816000820c241a0000000500982004000900522080500892006030480584c201108008000944b4186512020510084884500020520810096830484180000800822886010c00092022180504484092830406404c008040029800344a2004000d204800048104320225300160029208200304861005329040b04b0000520500420c84080c00c021244b20060120844240000020221021800100900300841b0020802912020090084802c205801144000000005a20040149820004a25848a0014d009a2030002184820902400092004520080410c26184112004424000812910484124800010100d021044160060100a0020c00802402920400c24100822424110034094930082080406004800820094000192820502020400190402400020c801140208245800128004021004244821868020224808908040220841908248121320040040a0012d100020104049044008a2024014814020980120890804d120a60a4826086500502404080894032120000c00086112c00000422100c02080020c309041200a2014080912c00c044200028029129824a0cb4000530100480812000c000861804009801104a01840009001100020348241800204820000808068205260208120124009a0090086180c109044100900801325864b0400912000480414020010510802104890892020422014414002c304201204921104009a2020004104502c041008a60908101201900201900228244040840921029041304b0100502000000c948808300804844a0106c000044a4420004832120094810810100580400432810802c201040229004109040a04040041224820008820100200a04844201140028064808260801104000100028848024061008141169224841204a0910520400104c248941001a2410404912c00800184c800168129040b44320041001020808100800304024908160840200201344048808204020908b4186522100430090102400486400012802910086094432084022c06400006804c20084030404910010484180480002822d82080400014020d20520c06092820ca04248101009100804108a2180502820484830810402104180016186112c001340a69020001020948b0002402d000244008024201a21244a01024100260008b6100c028221100b0890110000180406096820c20410080182020900020c84106002c00030802894010d244a0010804410182010094106812524100882804c20582430410890030024430024110102982084430900400000124092090c20024124c90916d020a6400004084410122104826800c02406010000994020480510024082000d820004200800025204044820904208840040100128001060340841005229204140228104101a41804160149208841004869801104061b0004006520c02130c82100820c20080c80106110120030430002810c065008200841324a01208301169008844940260001008801a0c80880102422404004916420126020092900c12880020c820020028241000a60105301820a0004912010800494006812520004130424080400120500c90016800006080892816d001000908060801029241940200009124a04904368000028a41b0420900c10884080814012422820410894184030922184ca01121009204104321024225044008140008104a21200128860220a44040a2892522502020414096400180034c940808108041848a29060100240b00841000320040840140948000200b0812014030c000a0006112c02d02010c00884402c80130c16984010122404810810102102084492100520c040800328141200221104300029228a00904a40008125001b00a4890402ca2500004104c108840240a01109100824940261049101260848928901205045108340028120041144861820224000344800965001801340028024309064a04908028009a44904b0000820c06114010010500522000c008809320a00a4082090810180114820890522800404016184020d004a0c30802002122404430004832026484800084420102520c028029208a04944008800301060840b4016000880104096110c101a24a00820105128864008a6086400c001800048044320240a08320941220a41804a4180110c04120ca41020000a2410812092c00d86424812004d02880434010182412824414814804820022130406980032084520004802c10c860a00a0112520922514480906810c044200b09104000240a0ca0006112100104816814802586100822902002484590424080130100020c14882402d20410490014000d040a40a29140128040a0c94186512422194032010120100100c061061020004a44268121008801904800841028224148929860004a2020c90116802186030014084c309064040208805321a0110002114030024004424990912486084c90804522c004208861104309204a44028024001020a00901865328244908a0004d00484520436980800084524002982c02c801348348924000a04204901904005a0104422812000926094022080c32920584896084810484000814196800880530082090932c04024880906002d20430092900c10480424430800112186430c32100100d025808260901300264b0400802832ca0114086810c02502190024884520582024894810c20c26584822006d10100480c061828329260008360045120a41a00101840128241140a2180032502084490880522502034c108144309a25a48b0810510182004ca2100800522094092094d204a6400c14916022c044a0020110d301821b0484086122d22400c06012410da40808821069009244304340069004265940a28948220825b0826896810804490000982d32c02104c94112422180124496804c309865048928125108a00b40b4086c304205148a48844225064b08349921324240304a2882d129861144a48961205a0434c92196820d864a4c32816d129a64b4cb6e

def wideSieve (mask r u w : Nat) : Nat :=
  removeMultiples u w ((List.range r).filter (fun t => mask.testBit t))

def Shared.wideValid (g : Shared) (mask r : Nat) : Prop :=
  r ≤ 22361 ∧ 1 ≤ g.start ∧ r ≤ g.start ∧ 2*(g.start+g.width) ≤ (2*r+1)^2 ∧
  wideSieve mask r g.start g.width = g.bits

instance (g : Shared) (mask r : Nat) : Decidable (g.wideValid mask r) := by
  unfold Shared.wideValid
  infer_instance

def Shared.concat (l r : Shared) : Shared :=
  ⟨l.start, l.width+r.width, (l.bits &&& lowBits l.width) ||| (r.bits <<< l.width)⟩

structure Tile where
  window : BinWindow
  K : Nat
  code : Nat
  values : Nat

namespace Tile

def ofPage (g : Shared) (K code values : Nat) : Tile :=
  ⟨⟨g.bits, g.start, [g.width]⟩, K, code, values⟩

def extreme (t : Tile) (d : Nat) := fieldAt 64 t.values (d/2)

def checkedWord (t : Tile) (d : Nat) (z : Nat × Nat) : Prop :=
  let i := indexAt t.code d
  (positiveMask.testBit d = true → certMin 6 d z.1 i ∧ t.extreme d = fieldAt 64 z.1 i) ∧
  (negativeMask.testBit d = true → certMax 6 d z.2 i ∧ t.extreme d = fieldAt 64 z.2 i)

instance (t : Tile) (d : Nat) (z : Nat × Nat) : Decidable (t.checkedWord d z) := by
  unfold checkedWord
  infer_instance

def lane (t : Tile) (d : Nat) : Prop :=
  t.checkedWord d (words 12 6 t.window.bits t.window.start d t.window.widths)

instance (t : Tile) (d : Nat) : Decidable (t.lane d) := by
  unfold lane
  infer_instance

def part (t : Tile) (start width : Nat) : Prop :=
  ∀ i < width, t.lane (start+i)

instance (t : Tile) (start width : Nat) : Decidable (t.part start width) := by
  unfold part
  infer_instance

theorem merge {t : Tile} {m n : Nat} (hl : t.part 0 m) (hr : t.part m n) :
    t.part 0 (m+n) := by
  intro i hi
  by_cases h : i < m
  · exact hl i h
  · have h' := hr (i-m) (by omega)
    rw [show m+(i-m) = 0+i by omega] at h'
    exact h'

def accepted (t : Tile) : Prop :=
  t.K ≤ 1442 ∧ safeWidth 12 6 t.window.start t.window.widths ∧ t.part 0 (t.K+1)

theorem verified {t : Tile} (hr : t.part 0 (t.K+1))
    (hc : t.K ≤ 1442 ∧ safeWidth 12 6 t.window.start t.window.widths) : t.accepted :=
  ⟨hc.1, hc.2, hr⟩

end Tile
end
end CentralRamp.Kernel2.Calc

/-!
Two independent arithmetic alternatives for the signed tile benchmarks.
The modulus after any number of folds is exact. The geometric builder has
a logarithmic fuel proof and uses only the binary digits of the count.
-/

namespace CentralRamp.Kernel2.Calc
noncomputable section

private theorem mask_pow (n : Nat) : lowBits n = 2^n-1 := by
  rw [lowBits, Nat.shiftLeft_eq, Nat.one_mul]

theorem mask_succ (n : Nat) : lowBits n + 1 = 2^n := by
  rw [mask_pow, Nat.sub_add_cancel (Nat.two_pow_pos n)]

def foldAt (z n : Nat) : Nat := (z &&& lowBits n) + (z >>> n)

theorem foldAt_mod (z b t : Nat) :
    foldAt z (b*t) % lowBits b = z % lowBits b := by
  have hp : 2^b % lowBits b = 1 % lowBits b := by
    rw [← mask_succ, Nat.add_mod_left]
  have hpow : 2^(b*t) % lowBits b = 1 % lowBits b := by
    rw [Nat.pow_mul, Nat.pow_mod, hp, ← Nat.pow_mod, Nat.one_pow]
  have hmul (a : Nat) : 2^(b*t)*a % lowBits b = a % lowBits b := by
    rw [Nat.mul_mod, hpow, ← Nat.mul_mod, Nat.one_mul]
  rw [foldAt, mask_pow (b*t), Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
  exact (Nat.add_mod_eq_add_mod_left _ (hmul (z / 2^(b*t))).symm).trans
    (congrArg (· % lowBits b) (Nat.mod_add_div z (2^(b*t))))

def foldDown (b z : Nat) : Nat → Nat
  | 0 => z % lowBits b
  | k+1 => foldDown b (foldAt z (b <<< k)) k

theorem foldDown_eq (b z k : Nat) : foldDown b z k = z % lowBits b := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    rw [foldDown, ih, Nat.shiftLeft_eq, foldAt_mod]

def foldedHistogram (k s u w d : Nat) : Nat :=
  let b := 2^k*d
  let z := rawHistogram k s u w d
  -- log2 is recursive in the kernel. Use the known length, not the word.
  let t := w / b + 1
  foldDown b z (t.log2+1)

theorem foldedHistogram_eq (k s u w d : Nat) :
    foldedHistogram k s u w d = histogram k s u w d := by
  simp only [foldedHistogram, histogram, foldDown_eq]

def foldedWords (b k s u d : Nat) : List Nat → Nat × Nat
  | [] => (0,0)
  | w :: ws =>
    let z := binWeight b u w (foldedHistogram k s u w d)
    let rest := foldedWords b k (s >>> w) (u+w) d ws
    (z.1+rest.1, z.2+rest.2)

theorem foldedWords_eq (b k s u d : Nat) (ws : List Nat) :
    foldedWords b k s u d ws = words b k s u d ws := by
  induction ws generalizing s u with
  | nil => rfl
  | cons w ws ih =>
    simp only [foldedWords, words, foldedHistogram_eq, ih]

def geometric (d n : Nat) : Nat → Nat
  | 0 => 0
  | k+1 =>
    let m := n/2
    let z := geometric d m k
    let both := z + (z <<< (d*m))
    if n % 2 = 0 then both else (both <<< d) + 1

private theorem double_product (d m z : Nat) (h : z*lowBits d + 1 = 2^(d*m)) :
    (z + (z <<< (d*m)))*lowBits d + 1 = 2^(d*(m+m)) := by
  rw [Nat.shiftLeft_eq, Nat.add_mul, Nat.mul_right_comm z (2^(d*m)) (lowBits d),
    Nat.add_right_comm _ _ 1, h, Nat.add_comm, Nat.mul_add d m m, Nat.pow_add]
  exact (Nat.succ_mul (z*lowBits d) (2^(d*m))).symm.trans
    (congrArg (· * 2^(d*m)) h)

private theorem odd_product (d m z : Nat) (h : z*lowBits d + 1 = 2^(d*m)) :
    ((z <<< d)+1)*lowBits d + 1 = 2^(d*(m+1)) := by
  rw [Nat.shiftLeft_eq, Nat.add_mul, Nat.one_mul, Nat.mul_right_comm z (2^d) (lowBits d),
    Nat.add_assoc, mask_succ, Nat.mul_add d m 1, Nat.mul_one, Nat.pow_add]
  exact (Nat.succ_mul (z*lowBits d) (2^d)).symm.trans (congrArg (· * 2^d) h)

theorem geometric_spec (d n k : Nat) (h : n < 2^k) :
    geometric d n k * lowBits d + 1 = 2^(d*n) := by
  induction k generalizing n with
  | zero =>
    have hn : n = 0 := by
      have h' : n < 1 := h
      omega
    subst n
    simp [geometric]
  | succ k ih =>
    rw [Nat.pow_add_one] at h
    have hm : n/2 < 2^k := by omega
    have hd := double_product d (n/2) _ (ih (n/2) hm)
    simp only [geometric]
    split
    · rename_i he
      rw [hd, show n/2+n/2 = n by omega]
    · rename_i ho
      rw [odd_product d _ _ hd, show n/2+n/2+1 = n by omega]

def shiftMarks (d n : Nat) : Nat :=
  if d = 0 then 0 else geometric d n (n.log2+1)

theorem shiftMarks_eq (d n : Nat) : shiftMarks d n = marks d n := by
  by_cases hd : d = 0
  · subst d
    simp [shiftMarks, marks, lowBits]
  have hp : 0 < lowBits d := by
    rw [mask_pow]
    have := Nat.one_lt_two_pow hd
    omega
  have hn : n < 2^(n.log2+1) := by
    by_cases h : n = 0
    · subst n
      exact Nat.two_pow_pos _
    exact (Nat.log2_lt h).mp (Nat.lt_succ_self _)
  have he : geometric d n (n.log2+1)*lowBits d = lowBits (d*n) :=
    Nat.add_right_cancel ((geometric_spec d n _ hn).trans (mask_succ (d*n)).symm)
  rw [shiftMarks, ite_eq_right hd, marks, ← he, Nat.mul_div_cancel _ hp]

def shiftSieve (u w : Nat) : List Nat → Nat
  | [] => lowBits w
  | t :: ts =>
    let d := 2*t+1
    let stripeBits := shiftMarks d (w/d+2) >>> ((u+t+1) % d)
    shiftSieve u w ts &&& (lowBits w ^^^ stripeBits)

theorem shiftSieve_eq (u w : Nat) (ts : List Nat) :
    shiftSieve u w ts = removeMultiples u w ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [shiftSieve, removeMultiples, stripe, ih, shiftMarks_eq]

def Shared.shiftValid (g : Shared) (mask r : Nat) : Prop :=
  r ≤ 22361 ∧ 1 ≤ g.start ∧ r ≤ g.start ∧ 2*(g.start+g.width) ≤ (2*r+1)^2 ∧
  shiftSieve g.start g.width ((List.range r).filter (fun t => mask.testBit t)) = g.bits

instance (g : Shared) (mask r : Nat) : Decidable (g.shiftValid mask r) := by
  unfold Shared.shiftValid
  infer_instance

theorem Shared.shift_iff (g : Shared) (mask r : Nat) :
    g.shiftValid mask r ↔ g.wideValid mask r := by
  rw [shiftValid, wideValid, wideSieve, shiftSieve_eq]

namespace Tile

def fastLane (t : Tile) (d : Nat) : Prop :=
  t.checkedWord d (foldedWords 12 6 t.window.bits t.window.start d t.window.widths)

instance (t : Tile) (d : Nat) : Decidable (t.fastLane d) := by
  unfold fastLane
  infer_instance

theorem fastLane_iff (t : Tile) (d : Nat) : t.fastLane d ↔ t.lane d := by
  rw [fastLane, foldedWords_eq, lane]

def fastPart (t : Tile) (start width : Nat) : Prop :=
  ∀ i < width, t.fastLane (start+i)

instance (t : Tile) (start width : Nat) : Decidable (t.fastPart start width) := by
  unfold fastPart
  infer_instance

theorem of_fastPart {t : Tile} {a w : Nat} (h : t.fastPart a w) : t.part a w :=
  fun i hi => (fastLane_iff _ _).mp (h i hi)

end Tile

end
end CentralRamp.Kernel2.Calc

/-! The scalar-only part of a tile certificate. The proof of the
36-bit table and its interpretation live in RampTilePrice. -/

namespace CentralRamp.Tile.Calc
open CentralRamp.Kernel2.Calc
noncomputable section

/- Low 11 bits for phi, high 25 bits for 3 * liteLo 12 d.
Indexed by d / 2. Only masked rows are used. -/
def prices : Nat :=
  0xa677c1d14a66f9fd9ea66777bbca65f4fbc0a65724d98000000000a646c1594a63e8d592000000000a62e1ad8e000000000a61d9ab48a61559510a60d11c68000000000a5fc7b520a5f42ad80a5ebd8b18a5e382460a5db2a528a5d2cdba4a5ca6fd76a5c20ecec000000000a5b1424a4a5a8d54f8a5a066b9ca597f5510a58f82450a58709398a57e8ed64a57612c98000000000000000000a55c8555ca553fa390000000000a542dcd56a53a47240a531b0508a52914d50000000000a517d64fca50f31c38a5068a320a4fddfc80a4f530ceca4ec7eb80a4e3cb430a4db11ce0000000000a4c998cc8a4c0d6474a4b810ac0a4af484ec000000000a49dab374a494d9d2e000000000000000000a47a4bd28a47169d26a46887b6ca45f9e418a456b34b0a44dc5318a444d2bc0a43bded1a000000000a429e7d16a420e7d14a417e4b60a40edd510a405d1360a3fcc3b5ca3f3b1d0aa3ea9b508000000000a3d865400a3cf47502a3c621ad0a3bcf94fea3b3cf4fc000000000a3a16c4a4a398364b0000000000a385be438a37c7db70a37335b48a369ec480a360a14eaa35750344a34dfc3e8a344a3c2c000000000a331e6ce0a32883c98a31f1c290a315b0460a30c41480a302cdab8a2f955cd4a2efdab60000000000a2dcd8ccea2d351ccca2c9c6330000000000a2b6a64c6a2ad0ead0a2a372c78a299d24c0000000000a28689cbca27cdd408a2732f2d0a26979c60a25fc2bc0a25608b20a24c48cb0a24284438000000000a22ef0bb8a225204a8a21b49b18a21170460a20793ca2a1fdb2a70000000000a1e9e1c9c000000000a1d600424000000000a1c20e2c0a1b80f492a1ae0a3e4a1a403b08a199f5ba0a18fe4c8a000000000a17bb5438a17196c20a167721e0a15d4ac80a1531ec7ea148ee2fca13eb9438a1347fb90000000000a11fff3cca115b6c20a10b6b2f4a10119b88a0f6c53fca0ec692a0a0e20bc68000000000000000000a0c2d2462a0b85fc14a0adea2e8a0a36ec5ca098eeb78a08e6a270a083dfbe8a07950c54000000000a06425300a05988c4ea04ee4adca0443dba8a03992448a02ee0a40a0242ac44a0196ec42000000000a003e943e9ff91fad00000000009fe37abf49fd8a0bd89fcdc22cc0000000009fb7f4bf00000000009fa21242c9f9718bc09f8c1c2309f81184269f760e4249f6b012c09f5fecb849f54d53480000000009f3e92c1a9f33694189f2839ab89f1d05ad09f11cd3789f068d2b49efb48c0e9eefffbc00000000009ed95a4089ecdff4060000000009eb738ba80000000009ea046a589e94d0bfc9e89533fa0000000009e72492a09e66bb3f49e5b25aa09e4f8bbf09e43ebba89e3845a109e2c9b3a09e20e92d00000000009e09733e49dfdaf3189df1e52949de616bde9dda40b9c9dce632289dc2813109db69abd60000000009d9eb5b709d92bbbd00000000009d7ab133c9d6ea3bca9d62902409d5673bc69d4a513000000000000000000009d25c73309d198ca309d0d4aaf89d00ffbb89cf4b32789ce85db609cdbff3b20000000009cc334b709cb6c2bac9caa4aa709c9dce3a89c9148a809c84bba6c0000000009c6b8fba00000000000000000009c459ab489c38e52649c2c283969c1f6230c9c12979e09c05c5b349bf8edb8e0000000009bdf25b8a9bd2372d09bc53f9f89bb8423409bab3d3489b9e2f2109b9119ac89b83fe33c0000000009b69b3af49b5c803769b4f451d09b42043729b34ba3709b276a2489b1a1136c0000000000000000009af1d7b189ae45f30c0000000009ac9562b09abbc735e9aae2d9e09aa08e35a9a92e5b580000000009a777cb549a69bab189a5bf42340000000000000000009a3261a300000000009a168534600000000099fa87a9800000000099de6322899d04433c99c21db3a00000000099a5b4336999772b34000000000997ad4af4996c79a88995e1121c994fa432a99412cb289932aaa1899242121099158ead000000000098f84bae098e99b31c98dae31a098cc222d098bd552a098ae80a0c989fa1b129890b82700000000009872c8abc9863c2ad09854b21b0000000000983676304982747a009818103009808ce2b800000000097ea2aa8897dac92f897cb5b9b897bbe6af497ac67258979cdb9f4978d472ee977da6a7c000000000975e46250974e87ae6973eba1b0972ee52e2971f0429400000000096ff212dc96ef1f2a000000000096cef8ad600000000096aea51e0969e68a64968e21ace967dd01dc966d729e0965d09294000000000963c122c4962b83258961aeb170960a45a8895f9942bc95e8d69d095d80d28095c737a2800000000095a565ab295946927095835f1c895724aa20956128aaa954ffa9c4953ebda40952d762a4000000000950abbaa094f94d25894e7cf9bc94d64326894c4ac1b094b30618094a152a94948f90292000000000946be42089459f928c9447ff1689435f92449423e2a869411be95093ff8ba8293ed4ca8000000000000000000093b6311f893a3b49a4939129276937e90240936be8168000000000934666a100000000009320aaa6a930db326892faac94092e79726492d47122892c13915092adf3a5e0000000000000000009273c0258926038a56924ca098c9238f398092253aa5092116e18891fd92a1c91e9a3a4a00000000091c19420891ad721ec91993e1809184f6a40000000000915c3497c9147b723a913327a380000000009109d29c090f50ba3290e03114090cb449f890b64322c90a12f920908c0a1d49076ce1f8000000000904c1ea229036a69b090211b168900b7c21c0000000008fe0021648fca259a88fb4329e00000000000000000008f71dd1e00000000008f4538a0a8f2ec4a088f183d1588f019d9cc8eeae79980000000008ebd231b08ea6281fc0000000008e77f19908e60b01f68e495994c8e31eb1f28e1a649a40000000008deb099c08dd33b1ea8dbb501448da34d1e68d8b309808d72fa9088d5aab1b08d42421de0000000000000000008cf8681a48cdf931388cc6a498c8cad9b1d28c94768f08c7b341ce8c61d81cc0000000008c2ec79c88c15161208bfb4692c8be1579908bc74d9c08bad271288b92de1608b787d1ba0000000008b43569b68b289598c8b0db38e08af2b51b08ad7941ae8abc520f08aa0f21680000000000000000008a4e061a48a321f1a28a161711489f9eb14889dd9e15c89c12d11089a4969988987df168000000000894dfe1688930d919089138d0d888f61a18c88d88313888bac3904889ce0160887ed59840000000008842440f08823c017e8805120fc87e63b97a87c73b1500000000008788bc17487693a9380000000008729b516e8709b112000000000000000000086a8929668687d48c08666e99188645d196000000000086030b95c85e15f15a85bf7f8b0000000000857b2c12c8558b38e085360995085132810800000000084ccc494a84a9429148485878d8000000000843d699208419068d483f46611883cf8c93c000000000838525938835f951368339c70cc8313bb93282ed710f082c6e30c882a0148fc827905908000000000822a1a0e882023f12481da1c0c00000000008189040f08160090908136c611a810d3811800000000080b9369140000000008063fd0908038e610e800d7f90c7fe1c68b07fb5b68d07f89529060000000007f2f870d87f021b1007ed4400807ea61e8dc7e77a18fa7e48c18a47e19818d80000000000000000007d896f8f07d589c0ee7d275f89c7cf5b88b87cc3a40e87c91208787c5e2e0e47c2ac80e20000000007bc29d0de7b8dd50c07b58908907b22cf8b47aec8d8a87ab5cc08c7a7e850d27a46b88b400000000079d57e8a0799c0b0a87962078847927710c678ec400c478b07606078740e8c07837068be00000000077bb030a0777c01890773c5087876fbee8b476bad10b27678fb07400000000075f30c0ac00000000000000000075243a8a674dda105074962c8a2744dd588474049786873ba6c89c736f4d07800000000072d61b8967287fc09400000000071e8888707197288787144a105c70f0ec08a709c008880000000006fee6086c6f959a0826f3b748546edfd207e0000000006e24550500000000006d62a08600000000006c9a4e8586c33828706bcade0486b605806c6af3d586a6a85490306a149606669a1b386400000000068b4ec860683adb04867be2f83c673ecd84866bc9585866376803865af258406523a105200000000064023904e636bf883c00000000062336584861909f84660e93402c603cdc8425f8b498300000000005e171803c5d53c703a5c89b90245bb8700285adf6983459fe06820000000000581f7002e00000000056164502a54ff3302853da2a81852a5b482451601b0185007570144e98f401e4d123581c00000000000000000047c40481645aefd80c43648e01240d8da0103dfb708083ab4fc80c36e22780a0000000002c89cb00624d64a00419252c802000000001

def rowData (d : Nat) := fieldAt 36 prices (d/2)
def phi (d : Nat) := rowData d &&& 2047
def discount (d : Nat) := rowData d >>> 11
def amount (v d : Nat) := fieldAt 64 v (d/2)

def row (v T w : Nat) (shell : Bool) (d : Nat) : Nat :=
  if positiveMask.testBit d then
    if shell then 0 else
      (liteHi 12 T - discount d) * ((2000000*w + phi d - 1)/phi d - amount v d)
  else if negativeMask.testBit d then
    (liteHi 12 T - discount d) *
      (if shell then amount v d else amount v d - 2000000*w/phi d)
  else 0

def Paid (v T w K rate : Nat) (shell : Bool) : Prop :=
  K ≤ 1442 ∧ T < (K+1)^3 ∧ tally (K+1) (row v T w shell) ≤ 2000000000*(w*rate)

instance (v T w K rate : Nat) (shell : Bool) : Decidable (Paid v T w K rate shell) := by
  unfold Paid
  infer_instance

def Leaf (v u w K small west east : Nat) : Prop :=
  Paid v (min 3000016896 (6*u)) w K small false ∧
  Paid v (min 3000016896 (6*(u+w))) w K west true ∧
  Paid v (min 3000016896 (3*(u+w))) w K east true

instance (v u w K small west east : Nat) : Decidable (Leaf v u w K small west east) := by
  unfold Leaf
  infer_instance

def Last (v u w K H small east : Nat) : Prop :=
  Paid v H w K small false ∧ Paid v (min H (3*(u+w))) w K east true

instance (v u w K H small east : Nat) : Decidable (Last v u w K H small east) := by
  unfold Last
  infer_instance

/-- The header of a scalar certificate. The packed value is shared with
the words checked by Kernel2.Calc.Tile, once per sign and modulus. -/
structure Entry where
  K : Nat
  v : Nat

def slice (F : Nat → Prop) (a n : Nat) := ∀ i < n, F (a+i)

instance (F : Nat → Prop) [DecidablePred F] (a n : Nat) :
    Decidable (slice F a n) := by unfold slice; infer_instance

theorem more {F : Nat → Prop} {m n : Nat} (p : slice F 0 m) (q : slice F m n) :
    slice F 0 (m+n) := by
  intro i hi
  by_cases h : i < m
  · exact p i h
  have hq := q (i-m) (by omega)
  rw [show m+(i-m) = 0+i by omega] at hq
  exact hq

theorem run {F : Nat → Prop} {n : Nat} (p : slice F 0 n) : ∀ i < n, F i := by
  intro i hi
  simpa only [Nat.zero_add] using p i hi

/- At bit 64*i+63 a stripe for q = 2*t+1 removes a comparison
only when q divides both 128*i+1 and d. The divisor finder is a hint.
Every individual removal is checked, even on non-squarefree input. -/
def hint (n : Nat) : Nat :=
  if n % 3 = 0 then 1 else if n % 5 = 0 then 2 else if n % 7 = 0 then 3
  else if n % 11 = 0 then 5 else if n % 13 = 0 then 6 else if n % 17 = 0 then 8
  else if n % 19 = 0 then 9 else if n % 23 = 0 then 11 else if n % 29 = 0 then 14
  else if n % 31 = 0 then 15 else if n % 37 = 0 then 18 else n/2

def excluded (d n : Nat) : Nat → Nat
  | 0 => 0
  | k+1 =>
    let t := hint n
    let q := 2*t+1
    if 0 < t ∧ q ∣ d then
      (stripe (64*d) q (t+1) <<< 63) ||| excluded d (n/q) k
    else 0

def heads (d : Nat) : Nat := marks 64 d <<< 63

def minFlags (d z i : Nat) : Prop :=
  i < d ∧ (residue 6 i).Coprime d ∧
  (((z+(guardBit 6-fieldAt 64 z i)*marks 64 d) ||| excluded d d 4) &&& heads d) = heads d

def maxFlags (d z i : Nat) : Prop :=
  i < d ∧ (residue 6 i).Coprime d ∧
  ((z+(guardBit 6-1-fieldAt 64 z i)*marks 64 d) &&& heads d) = 0

instance (d z i : Nat) : Decidable (minFlags d z i) := by unfold minFlags; infer_instance
instance (d z i : Nat) : Decidable (maxFlags d z i) := by unfold maxFlags; infer_instance

def flagsOK (code v d : Nat) (z : Nat × Nat) : Prop :=
  let i := indexAt code d
  (positiveMask.testBit d = true → minFlags d z.1 i ∧ amount v d = fieldAt 64 z.1 i) ∧
  (negativeMask.testBit d = true → maxFlags d z.2 i ∧ amount v d = fieldAt 64 z.2 i)

instance (code v d : Nat) (z : Nat × Nat) : Decidable (flagsOK code v d z) := by
  unfold flagsOK
  infer_instance

def scan (W : BinWindow) (code v d : Nat) : Prop :=
  flagsOK code v d (words 12 6 W.bits W.start d W.widths)

instance (W : BinWindow) (code v : Nat) : DecidablePred (scan W code v) := by
  intro d
  unfold scan
  infer_instance

end
end CentralRamp.Tile.Calc

/-! Joint AP computation with one 64-bit word for any set of divisors
of an odd parent. All rows use the original kernel2 lane permutation. -/

namespace CentralRamp.Tile.Calc
open CentralRamp.Kernel2.Calc
noncomputable section

/-- Reconstruct the common index before passing it to the histogram.
Identical parent calls can then share a reduction within one proof. -/
def withParent (D : Nat) (f : Nat → Nat) : Nat :=
  Nat.casesOn (motive := fun _ => Nat) D (f 0) (fun i => f (i+1))

theorem withParent_eq (D : Nat) (f : Nat → Nat) : withParent D f = f D := by
  cases D <;> rfl

def reduced (s u w d D : Nat) : Nat :=
  if d = D then histogram 6 s u w d else
    withParent D (histogram 6 s u w) % lowBits (64*d)

def treeWords (s u d D : Nat) : List Nat → Nat × Nat
  | [] => (0,0)
  | w :: ws =>
    let z := binWeight 12 u w (reduced s u w d D)
    let rest := treeWords (s >>> w) (u+w) d D ws
    (z.1+rest.1, z.2+rest.2)

def treeRow (W : BinWindow) (code v d D : Nat) : Prop :=
  D % 2 = 1 ∧ d ∣ D ∧ flagsOK code v d (treeWords W.bits W.start d D W.widths)

instance (W : BinWindow) (code v d D : Nat) : Decidable (treeRow W code v d D) := by
  unfold treeRow
  infer_instance

/-- An itinerary packs both the requested modulus and its common
parent. The covered row must be in the itinerary at the given index. -/
def orderAt (order i : Nat) := fieldAt 11 order i

def multi (W : BinWindow) (code v order parents i : Nat) : Prop :=
  let d := orderAt order i
  let D := fieldAt 24 parents i
  treeRow W code v d D

instance (W : BinWindow) (code v order parents : Nat) :
    DecidablePred (multi W code v order parents) := by
  intro i
  unfold multi
  infer_instance

def spans (K n order inverse : Nat) : Prop :=
  ∀ d < K+1, (positiveMask.testBit d = true ∨ negativeMask.testBit d = true) →
    let i := fieldAt 10 inverse (d/2)
    i < n ∧ orderAt order i = d

instance (K n order inverse : Nat) : Decidable (spans K n order inverse) := by
  unfold spans
  infer_instance

end
end CentralRamp.Tile.Calc

/-! A page proof can be recorded without importing the real-valued
interpretation. The parent rows use the eight original log prices. -/

namespace CentralRamp.Tile.Calc
open CentralRamp.Kernel2.Calc
noncomputable section

inductive Built : Shared → Prop where
  | checked {g : Shared} {r : Nat} (h : g.wideValid rootMask r) : Built g
  | join {l r : Shared} (hl : Built l) (hr : Built r)
      (he : r.start = l.start+l.width) : Built (l.concat r)

def single (g : Shared) : BinWindow := ⟨g.bits,g.start,[g.width]⟩

def eight (g : Shared) (w : Nat) : BinWindow :=
  ⟨g.bits,g.start,[w,w,w,w,w,w,w,w]⟩

structure Proved (g : Shared) (ws : List Nat) (u w : Nat) (e : Entry) : Prop where
  page : Built g
  layout : g.start = u ∧ g.width = w ∧ ws.sum = w
  cap : e.K ≤ 1442 ∧ safeWidth 12 6 u ws
  rows : ∃ code, slice (scan ⟨g.bits,u,ws⟩ code e.v) 0 (e.K+1)

def Done (u w : Nat) (e : Entry) : Prop := ∃ g ws, Proved g ws u w e

def Series (f : Nat → Entry) (a w i : Nat) : Prop := Done ((a+i)*w) w (f i)

theorem extend {f : Nat → Entry} {a w i : Nat}
    (hl : slice (Series f a w) 0 i) (hr : Series f a w i) :
    slice (Series f a w) 0 (i+1) := by
  apply more (m := i) (n := 1) hl
  intro j hj
  rw [show i+j = i by omega]
  exact hr

end
end CentralRamp.Tile.Calc

/-! A cache has a concrete natural number and its kernel-checked sieve
equality. The page indices appear in its type to check adjacency at every
join. No assumption on the supplied digits enters Built. -/

namespace CentralRamp.Tile.Calc
open CentralRamp.Kernel2.Calc
noncomputable section

structure Roots (r : Nat) where
  values : List Nat
  eq : values = (List.range r).filter (fun t => rootMask.testBit t)

structure Cache (u w : Nat) where
  bits : Nat
  valid : Built ⟨u,w,bits⟩

namespace Cache

def page {u w : Nat} (c : Cache u w) : Shared := ⟨u,w,c.bits⟩

def join {u a b : Nat} (x : Cache u a) (y : Cache (u+a) b) : Cache u (a+b) :=
  ⟨(x.page.concat y.page).bits,
    Built.join (l := x.page) (r := y.page) x.valid y.valid rfl⟩

def fits (r u w : Nat) : Prop :=
  r ≤ 22361 ∧ 1 ≤ u ∧ r ≤ u ∧ 2*(u+w) ≤ (2*r+1)^2

instance (r u w : Nat) : Decidable (fits r u w) := by unfold fits; infer_instance

def save {r u w z : Nat} (s : Roots r) (hb : fits r u w)
    (he : removeMultiples u w s.values = z) : Cache u w := by
  refine ⟨z,Built.checked (r := r) ?_⟩
  refine ⟨hb.1,hb.2.1,hb.2.2.1,hb.2.2.2,?_⟩
  change wideSieve rootMask r u w = z
  rw [wideSieve, ← s.eq]
  exact he

end Cache
end
end CentralRamp.Tile.Calc

/-!
One period D can serve several requested odd moduli d dividing D.
Each check first computes all 64-bit cells of the D histogram and then
reduces that packed word modulo 2^(64*d) - 1. The period may itself be
outside the range of requested moduli.
-/

namespace CentralRamp.Kernel2.Calc
noncomputable section
namespace Batch

universe u

/-- Evaluate a natural number before entering the continuation. -/
def strict {α : Sort u} (z : Nat) (f : Nat → α) : α :=
  Bool.rec (f z) (f z) (Nat.beq z 0)

theorem strict_eq {α : Sort u} (z : Nat) (f : Nat → α) :
    strict z f = f z := by
  unfold strict
  cases Nat.beq z 0 <;> rfl

end Batch

namespace Pool

structure Group where
  period : Nat
  targets : List Nat

def targetMask : List Nat → Nat
  | [] => 0
  | d :: ds => (1 <<< d) ||| targetMask ds

def mask : List Group → Nat
  | [] => 0
  | job :: jobs => targetMask job.targets ||| mask jobs

def wanted (K : Nat) : Nat := (positiveMask ||| negativeMask) &&& lowBits (K+1)

def enough (covered K : Nat) : Prop := covered &&& wanted K = wanted K

instance (covered K : Nat) : Decidable (enough covered K) := by
  unfold enough
  infer_instance

def reduce (z D d : Nat) : Nat :=
  let b := 64*d
  foldDown b z ((D/d).log2+1)

theorem reduce_eq (z D d : Nat) : reduce z D d = z % lowBits (64*d) := by
  simp only [reduce, foldDown_eq]

def row (g : Shared) (code v D z d : Nat) : Prop :=
  d % 2 = 1 ∧ d ∣ D ∧
    CentralRamp.Tile.Calc.flagsOK code v d
      (binWeight 12 g.start g.width (if d = D then z else reduce z D d))

instance (g : Shared) (code v D z d : Nat) : Decidable (row g code v D z d) := by
  unfold row
  infer_instance

def check (g : Shared) (code v : Nat) (job : Group) : Bool :=
  decide (job.period % 2 = 1) &&
  Batch.strict (foldedHistogram 6 g.bits g.start g.width job.period) fun z =>
    job.targets.all (fun d => decide (row g code v job.period z d))

def ok (g : Shared) (code v : Nat) (jobs : List Group) : Prop :=
  jobs.all (check g code v) = true

instance (g : Shared) (code v : Nat) (jobs : List Group) : Decidable (ok g code v jobs) := by
  unfold ok
  infer_instance

theorem targetMask_bit {d : Nat} {ds : List Nat} :
    (targetMask ds).testBit d = true ↔ d ∈ ds := by
  induction ds with
  | nil => simp [targetMask]
  | cons a ds ih =>
    rw [targetMask, Nat.testBit_or, Bool.or_eq_true, Nat.shiftLeft_eq, Nat.one_mul,
      Nat.testBit_two_pow, decide_eq_true_eq, ih, List.mem_cons]
    rw [eq_comm (a := a) (b := d)]

theorem mask_bit {d : Nat} {jobs : List Group} :
    (mask jobs).testBit d = true → ∃ job ∈ jobs, d ∈ job.targets := by
  induction jobs with
  | nil => simp [mask]
  | cons job jobs ih =>
    rw [mask, Nat.testBit_or, Bool.or_eq_true, targetMask_bit]
    rintro (h | h)
    · exact ⟨job, List.mem_cons_self, h⟩
    · obtain ⟨j,hj,hm⟩ := ih h
      exact ⟨j, List.mem_cons_of_mem _ hj, hm⟩

theorem row_of_ok {g : Shared} {code v : Nat} {jobs : List Group}
    (hc : ok g code v jobs) {d : Nat} (hd : (mask jobs).testBit d = true) :
    ∃ D, D % 2 = 1 ∧ row g code v D (histogram 6 g.bits g.start g.width D) d := by
  obtain ⟨job,hj,hm⟩ := mask_bit hd
  have ht := List.all_eq_true.mp hc job hj
  rw [check, Bool.and_eq_true, decide_eq_true_eq, Batch.strict_eq,
    foldedHistogram_eq] at ht
  exact ⟨job.period, ht.1, of_decide_eq_true (List.all_eq_true.mp ht.2 d hm)⟩

end Pool
end
end CentralRamp.Kernel2.Calc

/-! One AP pass for eight consecutive leaves and their common parent.
Each target d uses a single lifted period D on each leaf. Only the
weighted words are added. The eight leaf extrema are checked separately. -/

namespace CentralRamp.Tile.Calc.Band
open CentralRamp.Kernel2.Calc
noncomputable section

structure Tag where
  code : Nat
  entry : Entry

def Tag.check (t : Tag) (d : Nat) (z : Nat × Nat) : Bool :=
  decide (d ≤ t.entry.K → flagsOK t.code t.entry.v d z)

structure Group where
  page : Shared
  width : Nat
  parent : Tag
  children : List Tag

def widths (w n : Nat) := List.replicate n w

def leafReady (u w K : Nat) : List Tag → Bool
  | [] => true
  | t :: ts => decide (t.entry.K ≤ K ∧ safeWidth 12 6 u [w]) &&
    leafReady (u+w) w K ts

def layout (g : Group) (K : Nat) : Prop :=
  K ≤ 1442 ∧ g.parent.entry.K ≤ K ∧
  g.page.width = (widths g.width g.children.length).sum ∧
  safeWidth 12 6 g.page.start (widths g.width g.children.length) ∧
  leafReady g.page.start g.width K g.children = true

instance (g : Group) (K : Nat) : Decidable (layout g K) := by
  unfold layout
  infer_instance

/-- Materialize each common-period histogram before processing the divisors. -/
def fetch (s u w D : Nat) : Nat → (List Nat → Bool) → Bool
  | 0, next => next []
  | n+1, next =>
    Batch.strict (foldedHistogram 6 s u w D) fun z =>
      fetch (s >>> w) (u+w) w D n fun zs => next (z :: zs)

def project (D d z : Nat) := if d = D then z else Pool.reduce z D d

/-- The computed sum and a Boolean for the children share all the words. -/
def collect (u w D d : Nat) : List Tag → List Nat → (Nat × Nat) × Bool
  | [], [] => ((0,0),true)
  | t :: ts, z :: zs =>
    let a := binWeight 12 u w (project D d z)
    let b := collect (u+w) w D d ts zs
    ((a.1+b.1.1,a.2+b.1.2),t.check d a && b.2)
  | _, _ => ((0,0),false)

def target (g : Group) (D : Nat) (zs : List Nat) (d : Nat) : Bool :=
  let result := collect g.page.start g.width D d g.children zs
  decide (d % 2 = 1 ∧ d ∣ D) && result.2 && g.parent.check d result.1

def check (g : Group) (job : Pool.Group) : Bool :=
  decide (job.period % 2 = 1) &&
  fetch g.page.bits g.page.start g.width job.period g.children.length fun zs =>
    job.targets.all (target g job.period zs)

def ok (g : Group) (jobs : List Pool.Group) : Prop := jobs.all (check g) = true

instance (g : Group) (jobs : List Pool.Group) : Decidable (ok g jobs) := by
  unfold ok
  infer_instance

/-- Keep the large numerical proofs independent of real-analysis imports. -/
inductive Checked (g : Group) : Nat → Prop where
  | part {jobs : List Pool.Group} (h : ok g jobs) : Checked g (Pool.mask jobs)
  | join {A B : Nat} (ha : Checked g A) (hb : Checked g B) : Checked g (A ||| B)

structure Ready (g : Group) (K M : Nat) : Prop where
  page : Built g.page
  bounds : layout g K
  rows : Checked g M
  cover : Pool.enough M K

def Completed (leaf parent : Nat → Entry) (w j : Nat) : Prop :=
  ∃ g K M, Ready g K M ∧ g.page.start = (16+j)*(8*w) ∧ g.width = w ∧
    g.parent.entry = parent j ∧
    g.children.map Tag.entry = (List.range 8).map (fun i => leaf (8*j+i))

def Solo (f : Nat → Entry) (w j : Nat) : Prop :=
  ∃ g K M, Ready g K M ∧ g.page.start = (128+j)*w ∧ g.width = w ∧
    g.children.map Tag.entry = [f j]

theorem appendOne {P : Nat → Prop} {j : Nat} (hl : slice P 0 j) (hr : P j) :
    slice P 0 (j+1) := by
  apply more (m := j) (n := 1) hl
  intro i hi
  rw [show j+i = j by omega]
  exact hr

theorem first {P : Nat → Prop} (hp : P 0) : slice P 0 1 := by
  intro i hi
  rw [show 0+i = 0 by omega]
  exact hp

end
end CentralRamp.Tile.Calc.Band

/-! Source compression only. Decoded amounts are checked again both by
the AP word comparisons and by the integer price inequalities. -/

namespace CentralRamp.Tile.Calc.Codec
open CentralRamp.Kernel2.Calc
noncomputable section

/-- Separate the two halves of every block until each b-bit lane
occupies exactly one 64-bit slot. -/
def widen (b size z : Nat) : Nat → Nat
  | 0 => z
  | k+1 =>
    let h := 1 <<< k
    let mask := lowBits (b*h) * marks (128*h) (size/(2*h))
    let left := z &&& mask
    widen b size (left + ((z-left) <<< ((64-b)*h))) k

def signs : Nat :=
  widen 1 1024
    0x1401a75fa266fb50702441adcb0222eac11ce77c1a8601d238b4202a35244aca43516d08d032281ca9d62a3512352b9d8e090348204ce44999c8e95551c06c421ea385242069b85ea803258607d703901a1c52a80ec451a0b0481
    10 * lowBits 64

def leaf (u w counts extra : Nat) : Nat :=
  let all := widen 12 1024 counts 10 + (widen 8 128 extra 7 <<< 12)
  let pos := all &&& signs
  pos * liteLo 12 (2*u+1) + (all-pos) * liteHi 12 (2*(u+w)-1)

def parent (amounts extra : Nat) : Nat :=
  widen 40 1024 amounts 10 + (widen 8 32 extra 5 <<< 40)

end
end CentralRamp.Tile.Calc.Codec
