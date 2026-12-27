namespace Conjectures.Goldbach.BmorPsiPerQSmall

noncomputable section

universe u

def brk {α : Sort u} (x : α) : α := x

def forceNat {α : Sort u} (x : Nat) (k : Nat → α) : α :=
  Bool.rec (k x) (k x) (Nat.beq x 0)

def forceSmall {α : Sort u} (n : Nat) (k : Nat → α) : α :=
  Nat.rec (motive := fun _ => α) (k 0) (fun n1 _ => k (Nat.succ n1)) n

def slotSumPure (w : Nat) : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => Nat.add (slotSumPure w n f) (Nat.shiftLeft (f n) (Nat.mul w n))

def simdH64 (d : Nat) : Nat := slotSumPure 64 d (fun _ => Nat.shiftLeft 1 63)

def totientFast (q : Nat) : Nat :=
  ((List.range q).filter fun r => Nat.beq (Nat.gcd r q) 1).length

abbrev cutoff : Nat := 2160

abbrev knotStep : Nat := 393216

abbrev firstBlock : Nat := 5086

abbrev lastBlock : Nat := 23248

abbrev knotCount : Nat := 18162

abbrev firstKnot : Nat := firstBlock * knotStep

abbrev upper : Nat := lastBlock * knotStep

abbrev pairMax : Nat := upper / cutoff

def knot (j : Nat) : Nat := firstKnot + knotStep * j

def knotSub (sD jj : Nat) : Nat := firstKnot + (knotStep / sD) * jj

abbrev mDen : Nat := 10000

def mSegC0Tbl : Nat := 0x32358069c69430f6b695b6752fb89bc5064a2e7b323f10ab2d3e92a28c3c2c02b0b7f2b52ac790686d1b298d46a0ac9a2853c9c593ee271b1cf619b125e35517a8aa24ac74ef85402376839e01ed22417d3a4180210d809de21d1fda795ec2a21ea88dde20d41d77b7d0cf7b1c4805df98b71b1985bb1c0f19ec3f40ccbc18c03a41866817958f2fdd99166c4be64bd915447bde02df141e425f8bfc12f9b45e8a5811d6cfd5176b10b5c193d9740f96a4bc8c440e799c34c52a0d5ed03435870c466906777c0b309121d9630a1d9383fe31090db8aa7789

def mSegC1Tbl : Nat := 0x9f989be59f32a2779eda5a3e9e8c771f9e25db229db33afe9d529b079ce810a09c8fb6329c1d34399bb5d4a59b33da4a9abd852e9a4269b299c96798993fde8998b4a4b5982e25a3978a6b3e96f675d9964e4e1d95add96594ffff7a94418ba09381da7a92b7399791db405c91053dd8900eb5998f0d7e948dfb0a198cda0e958b94022c8a32da1c88cf2dac8723569c

def mSegC2Tbl : Nat := 0x106e1912196f13f716231e831e601e1816851c5f16cc1e2d1de4208e1b2e238c21991e2e272b24192b14297e2b2f305033da32a2375d36903d324028449546524fb15d7b575f668f

def mSegC0 (s : Nat) : Nat :=
  Nat.land (Nat.shiftRight mSegC0Tbl (Nat.mul 48 (Nat.min s 35))) 0xffffffffffff

def mSegC1 (s : Nat) : Nat :=
  Nat.land (Nat.shiftRight mSegC1Tbl (Nat.mul 32 (Nat.min s 35))) 0xffffffff

def mSegC2 (s : Nat) : Nat :=
  Nat.land (Nat.shiftRight mSegC2Tbl (Nat.mul 16 (Nat.min s 35))) 0xffff

def mSegOf (j : Nat) : Nat := Nat.min (Nat.div j 512) 35

def mNum (j : Nat) : Nat :=
  let s := mSegOf j
  let u := Nat.sub j (Nat.mul 512 s)
  Nat.add (Nat.add (mSegC0 s) (Nat.mul (mSegC1 s) u)) (Nat.mul (Nat.mul (mSegC2 s) u) u)

def mNumSub (sD jj : Nat) : Nat :=
  let s := mSegOf (Nat.div jj sD)
  let u := Nat.sub jj (Nat.mul sD (Nat.mul 512 s))
  Nat.add
    (Nat.add (Nat.mul (Nat.mul sD sD) (mSegC0 s)) (Nat.mul (Nat.mul sD (mSegC1 s)) u))
    (Nat.mul (Nat.mul (mSegC2 s) u) u)

def bud2P (b0 s1 b1 s2 j : Nat) : Nat :=
  Nat.min (Nat.add b0 (Nat.mul s1 j)) (Nat.add b1 (Nat.mul s2 j))

abbrev logScale : Nat := 2 ^ 48

abbrev logMantissa : Nat := 512

abbrev logFudge : Nat := 2 ^ 30

abbrev srShift : Nat := 20

abbrev srScale : Nat := 2 ^ 28

def logTerm (a b i : Nat) : Nat :=
  (2 * logScale * (a - b) ^ (2 * i + 1)) / ((2 * i + 1) * (a + b) ^ (2 * i + 1))

def logLowerGo (a b : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => logLowerGo a b n (Nat.add acc (logTerm a b n))

def logLowerPure (a b : Nat) : Nat := logLowerGo a b 16 0

def natEvery (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, first => if f first then natEvery f n (first + 1) else false

def v4_mantissaTbl : Nat := 0xb1320ff67c31b0f1f7ed231cb0b1cfd3bd7cb07197a23c3fb0314f508a42aff0f6d68c42afb08e2c20e6af70154920aeaf2f8c255de9aeeef2b8a4c1aeae48fabb21ae6d8ee360b5ae2cc46a4ee8adebe98738dcadaafe31cb63ad6a0261acf3ad28f60e7daaace7d92fd73daca6abbd4cfeac656dae6bc6ac241efab9fcabe2bf99b786aba14f82ddc7ab5fcead9f96ab1e3d116938aadc9aa5a058aa9ae761a401aa59233ccc9caa174e2e6be1a9d5682dccd4a993713233bda9516932de26a90f502702caa8cd2605d19ba88aeac673afa8489e600b3ba80640c9b39ba7c3d1fa8132a78151e9816fa73ec08dbad7a6fc1dde2cd8a6b969d1cfe2a676a45f9551a633cd7e676ba5f0e5252956a5adeb4ab70fa56adfe5e564a527c2ed81f0a4e49458530ea4a1541d17d9a45e02328817a41a9e8f5440a3d7292a256ca393a1f99d4fa35008f45633a30c5e10e2f0a2c8a145cedda284d2899dd0a240f1d2cc1aa1fcff17ce6ba1b8fa4f11e6a174e36efbfda130ba6dea84a0ec7f42338fa0a831e2257aa063d24406e1a01f605e168a9fdadc268b739f96459394ae9f519c9b59759f0ce133f9069ec813538ab19e8332f01dc69e3e3fffb98a9df93a785d329db4224fffd99d6ef77c907c9d29b9f3f5ea9ce469ac0eb99c9f069ab14a9c5990b5abb49c1407f2c3c69bce6c47b6ea9b88bdaa3a369b42fc0ffa539afd276e9b6f9ab73fbbb9459a7144ece70a9a2b36f7af5999e515d19447999ee1700f35995899c890e499123ed0815d98cbd07d3fed98854ec42313983eb99a788097f810f5850c97b154ca84a4976a850eaa4c9723a1b7200c96dcaab906ea9695a00976df964e819d7eca96074f6a246e95c00964645e9578af8131ff953141b5776c94e9bff6157d94a22a37e3b4945a806fb0359412c2923fb993caf0944d8193830a6a8b5a933b1009a18292f301662e9c92aade74c7b89262a729f838921a5b7a41c491d1fb5a1c4b918986bdf5f49140fd9a330790f85fe32df390afad8d37359066e68c9556901e0ad584dd8fd51a5c38448f8c1514d7e78f42faf381ff8ef9cbec4a988eb087f33b798e672efc542c8e1dc0fb89db8dd43de4c75b8d8aa5abed0e8d40f844d0e48cf735a33e458cad5dbaf60b8c63707fae718c196de513128bcf55dec4c88b85286059b58b3ae55d5d2a8af08cc94fa18aa61e97a6a88a5b9abbcce18a11012921e489c651d2fa44897b8cac9f788930b1a94fcd88e5c0bc3e62889ab9d8930f884f9cf16a5e880469f9d58387b920e4da44876dc1a572f487224c2e8e5e86d6c0730fbd868b1e65ceb0863f65f9972385f39721294c85a7b1cf399b855bb5f670a1850fa3896b0f84c37a7ab9a484773abce11a842ae4425a2283de76fd914a8391f2e0e6f4834557deaf4882f8a5e9322982abdcf2ab15825efced4931821205cb2f2481c4f77e73148177d1f91e90812a952d2e8480dd410c9329808fd5892ff880425294db967ff4b8215fcb7fa70620796d7f593c83d8507f0b5b3d1f377ebd623de3c67e6f5177ae777e2128dbfa777dd2e85c35ac7d848fe9c09c7d361f75ee597ce796f204747c98f64f3aeb7c4a3d7ebc157bfb6c71a4a27bac831903727b5d8165d9947b0e67491a2e7abf34b3aa707a6fe99661827a2085e2086e79d109875a187981747703217931c6a1a1d678e1fff7c63178922069f1ac784227e8974077f216641b5277a1ebccd3967751a813070d77014b26ede176b0d4f8b160766045786be0760f9c9628b875beda41e41b756dfe6b8b15751d0902fb7474cbf9f803a9747ad13a62ce74298eb9c87573d83265d4a57386bc2e17cb73352c02129472e381d135e67291bd8ae2cd723fdf1e6a6371ede67b0db5719bd38ffdbb7149a64c5b3770f75e9f36b170a4fc77904970527fc457bb6fffe8746c3e6fad36769c696f5a69b9a62a6f07822c36af6eb47fbcea416e61625a4c3e6e0e29f2d7036dbad674f3c66d6767cefa9a6d13ddef32396cc038c3d0046c6c783af7ec6c189c42bc4b6bc4a4c91ddb6b7091bc0b9e6b1c630962be6ac8189eee7c6a73b26a681b6a1f305976c169ca9259af616975d85894ad6921024396e668cc100813e46877019356e26821d6d2986e67cc8fb2fe5c67772c219b986721ac0b701e66cc0f5d68d4667656045f7e66207fed1a9765ca8d044d4165747d369723651e5070845764c8069e8d4864719fad169c641b1b88711663c47a1cd987636dbb5678976316df2162cd62bfe56998596268ce1b050462119921801361ba4668cc2a6162d5dc972c610b47687a2760b39af7f931605bd076834d6003e7cf724f5fabe0ee0aba5f53bbbd7bad5efb7828deba5ea3161b37d15e4a957f751b5df1f6406ede5d993848e76b5d405b838ae65ce75fdaef3b5c8e453993fe5c350b89e2445bdbb2b62c845b823aa8ae835b28a34b8d225aceec88d64d5a75164a80d25a1b207a6c4e59c10b0260f45966d5cc0f82590c80c1111a58b20bcae719585776d2fb0057fcc1c29e4a57a1ec830a505746f6fd602256ebe11aa8695690aac3d33b563553e1b80555d9dc5d1565557e441e90f755228b0eb74554c6b115fb99546ab61cb7dc540e9a0b2c7053b25cc980055355fe3fbf8652f97e55dde0529cdcf3b3e352401a01002251e3356566ca51862f087176512906d18f0d50cbbca8139b506e5073382c5010c21a1a9b4fb31183bd794f553e9707d74ef7493ac5294e993155a5134e3af6ce3b484ddc998aff5c4d7e19724ca24d1f766a61f24cc0b05961914c61c72551014c02bab418d04ba38aeb84714b4437b142114ae4c0eae2714a85267dd8aa4a25684f7a1649c58644fe11496580437dd54905562ff44b48a507ef3de048449566185347e3fe7922874783430cdc5747226305a66446c15e47c1e9466034b7508b45fee6385421459d72aeae96453bd9fe219e44da1c0a4e9d447838b6b66f44162fe6b92743b4017d95f24351ad5e6ada42ef336c348f428c9389ce3f4229cd99f15941c6e17f35614163cf1c0fab41009652d33e409d3705b0884039b116b53d3fd60467cc0c3f7230dabc783f0e36512a9d3eaa14ac96f33e45cbce5e1c3de15b97b8af3d7cc3e9baf23d1804a554b23cb31dab50fa3c4e0edc55e23be8d818e4563b83794157d63b1df235e6373ab842d69f743a526b036d6439ec6a9c1388398641802ec5391fef8f353138b974a875c53852d0ab182e37ec03761c8637850ce85b15371dece0841536b6a33d1f68364f2fdc8c6035e7929d017c357fcb5c8c213517d9f9105b34afbe5048993447783fc56733df07a4ed3033766c5cfbf4330da64502ff32a4b539e8a9323b9918681531d251bd10d63168df0446c030ff40ca418e309576eb0ca0302b814286ac2fc15fac61822f57120421ae2eec98251e3f2e81f1ea806c2e171f2f43512dac1fce339f2d40f3a1ef522cd59a84e5562c6a1451554b2bfe60e14f242b92800eb2e22b2671b3303d2aba35a846582a4dcbc7436529e133e9445d29746de734a729077999cdc4289a56d996f7282d057ee4f327bf8561d9892751d65a634426e3f8403d1c2675eaeaee192607ae31c8fd259941ebebe2252aa5f03fe724bbda1578d3244cde3214b223ddb21c5b82236e55aa5ecc22fec8b1f949228f0b08ce83221f1c844a7021aefcf9a11b213eac3dce3120ce2a2594af205d76857e771fec9131dbe81f7b79fec37b1f0a30c011601e98b54967111e27076e2af01db5270187d61d4313d66cb11cd0cdbf8c111c5e548f5bc41beba81814641b78c82bb0ea1b05b49bee411a926d3a4ad31a1ef1d8061b19ab4246203219375e55595c18c345d63197184ef898e82617da766d7b111765bf23a6bc16f0d28ae569167bb0726ebf160658a9374e1590cafdf01a151b073f061614a50d3aa1ae142edcbea64513b87598b1b41341d7961bcf12cb0283f5db1253f62f0a1211dcb263db17116536eea37810ed839b55241075983598e30ffd7488cdc70f85186008b00f0c838613af0e93b5c56d830e1aaee8490e0da16eb88cb60d27f4ffd1e60cae418764700c34541841fa0bba2c7b196c0b3fca784a5d0ac52dd7e4710a4a5661a6c709cf43dcff5d0953f6110a7208d86cc491eb085ca7be0caf07e0a6c39e0c0764699b150c06e7f009ebe2066b39d5472f05ee46c1f56b057116946e3304f3a910d1a70475fdfae7ba03f815161f7e0379ee258e8602fb88ebf020027ce52ba4b301fe02a6b106017ee11ebd8100ff80551587007fe00aa6ab000000000000

def mantissaRead (i : Nat) : Nat :=
  Nat.land (Nat.shiftRight v4_mantissaTbl (Nat.mul 48 i)) 0xffffffffffff

def mantissaMatches (i : Nat) : Bool :=
  Nat.beq (mantissaRead i) (logLowerPure (512 + i) 512)

def mantissaFast (k : Nat) : Nat :=
  Bool.rec (logLowerPure k 512) (mantissaRead (Nat.sub k 512)) (Nat.ble 512 k && Nat.blt k 1024)

def fastLogLo (p : Nat) : Nat :=
  let e := Nat.log2 p
  let u := Nat.shiftLeft 1 e
  let pm := Nat.shiftLeft p 9
  let k := Nat.shiftRight pm e
  let r := Nat.land pm (Nat.sub u 1)
  let z := Nat.div (Nat.shiftLeft r 48) (Nat.mul u k)
  let m := Nat.add (Nat.add (Nat.mul e 195103586505159) (mantissaFast k)) z
  Nat.sub m 1073741824

def fastLogHi (p : Nat) : Nat :=
  let e := Nat.log2 p
  let u := Nat.shiftLeft 1 e
  let pm := Nat.shiftLeft p 9
  let k := Nat.shiftRight pm e
  let r := Nat.land pm (Nat.sub u 1)
  let z := Nat.div (Nat.shiftLeft r 48) (Nat.mul u k)
  let m := Nat.add (Nat.add (Nat.mul e 195103586505159) (mantissaFast k)) z
  Nat.add (Nat.add m (Nat.mul 17 e)) 18

def ryLogLo (p : Nat) : Nat := Nat.shiftRight (fastLogLo p) srShift

def ryLogHi (p : Nat) : Nat := Nat.add (Nat.shiftRight (fastLogHi p) srShift) 1

def checkKnotBudget1042Step (phi sD bR0 rS1 bR1 rS2 bS0 sS1 bS1 sS2 j : Nat) : Bool :=
  let step := Nat.div knotStep sD
  let bR := Nat.max (bud2P bR0 rS1 bR1 rS2 j) (bud2P bR0 rS1 bR1 rS2 (Nat.add j 1))
  let bS := Nat.max (bud2P bS0 sS1 bS1 sS2 j) (bud2P bS0 sS1 bS1 sS2 (Nat.add j 1))
  let tot := Nat.add (Nat.add (Nat.add bR 7800) bS) 25
  Nat.ble
    (Nat.mul (Nat.mul (Nat.add (Nat.mul tot phi) step) 1042) (fastLogHi (knot (Nat.add j 1))))
    (Nat.shiftLeft (Nat.mul (knot j) phi) 48)

def checkKnotBudget1042 (phi sD bR0 rS1 bR1 rS2 bS0 sS1 bS1 sS2 : Nat) : Bool :=
  natEvery (checkKnotBudget1042Step phi sD bR0 rS1 bR1 rS2 bS0 sS1 bS1 sS2) knotCount 0

def repK (k : Nat) : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun x _ => x)
    (fun _ ih x s =>
      let y := Nat.lor x (Nat.shiftLeft x s)
      brk (ih y (Nat.add s s))) k

def pat2K (Lp d : Nat) : Nat :=
  let n := Nat.succ (Nat.div Lp d)
  let k := Nat.log2 n
  let u := repK k 1 d
  Nat.lor u (Nat.shiftLeft u (Nat.mul (Nat.sub n (Nat.shiftLeft 1 k)) d))

set_option maxRecDepth 20000 in
def seeds2160 : List (Nat × Nat × Nat) := [
  (5,4,0), (7,1,5), (11,9,1), (13,2,10), (17,14,2), (19,3,15), (23,19,3), (29,24,4),
  (31,5,25), (37,6,30), (41,34,6), (43,7,35), (47,39,7), (53,44,8), (59,49,9), (61,10,50),
  (67,11,55), (71,59,11), (73,12,60), (79,13,65), (83,69,13), (89,74,14), (97,16,80), (101,84,16),
  (103,17,85), (107,89,17), (109,18,90), (113,94,18), (127,21,105), (131,109,21), (137,114,22), (139,23,115),
  (149,124,24), (151,25,125), (157,26,130), (163,27,135), (167,139,27), (173,144,28), (179,149,29), (181,30,150),
  (191,159,31), (193,32,160), (197,164,32), (199,33,165), (211,35,175), (223,37,185), (227,189,37), (229,38,190),
  (233,194,38), (239,199,39), (241,40,200), (251,209,41), (257,214,42), (263,219,43), (269,224,44), (271,45,225),
  (277,46,230), (281,234,46), (283,47,235), (293,244,48), (307,51,255), (311,259,51), (313,52,260), (317,264,52),
  (331,55,275), (337,56,280), (347,289,57), (349,58,290), (353,294,58), (359,299,59), (367,61,305), (373,62,310),
  (379,63,315), (383,319,63), (389,324,64), (397,66,330), (401,334,66), (409,68,340), (419,349,69), (421,70,350),
  (431,359,71), (433,72,360), (439,73,365), (443,369,73), (449,374,74), (457,76,380), (461,384,76), (463,77,385),
  (467,389,77), (479,399,79), (487,81,405), (491,409,81), (499,83,415), (503,419,83), (509,424,84), (521,434,86),
  (523,87,435), (541,90,450), (547,91,455), (557,464,92), (563,469,93), (569,474,94), (571,95,475), (577,96,480),
  (587,489,97), (593,494,98), (599,499,99), (601,100,500), (607,101,505), (613,102,510), (617,514,102), (619,103,515),
  (631,105,525), (641,534,106), (643,107,535), (647,539,107), (653,544,108), (659,549,109), (661,110,550), (673,112,560),
  (677,564,112), (683,569,113), (691,115,575), (701,584,116), (709,118,590), (719,599,119), (727,121,605), (733,122,610),
  (739,123,615), (743,619,123), (751,125,625), (757,126,630), (761,634,126), (769,128,640), (773,644,128), (787,131,655),
  (797,664,132), (809,674,134), (811,135,675), (821,684,136), (823,137,685), (827,689,137), (829,138,690), (839,699,139),
  (853,142,710), (857,714,142), (859,143,715), (863,719,143), (877,146,730), (881,734,146), (883,147,735), (887,739,147),
  (907,151,755), (911,759,151), (919,153,765), (929,774,154), (937,156,780), (941,784,156), (947,789,157), (953,794,158),
  (967,161,805), (971,809,161), (977,814,162), (983,819,163), (991,165,825), (997,166,830), (1009,168,840), (1013,844,168),
  (1019,849,169), (1021,170,850), (1031,859,171), (1033,172,860), (1039,173,865), (1049,874,174), (1051,175,875), (1061,884,176),
  (1063,177,885), (1069,178,890), (1087,181,905), (1091,909,181), (1093,182,910), (1097,914,182), (1103,919,183), (1109,924,184),
  (1117,186,930), (1123,187,935), (1129,188,940), (1151,959,191), (1153,192,960), (1163,969,193), (1171,195,975), (1181,984,196),
  (1187,989,197), (1193,994,198), (1201,200,1000), (1213,202,1010), (1217,1014,202), (1223,1019,203), (1229,1024,204), (1231,205,1025),
  (1237,206,1030), (1249,208,1040), (1259,1049,209), (1277,1064,212), (1279,213,1065), (1283,1069,213), (1289,1074,214), (1291,215,1075),
  (1297,216,1080), (1301,1084,216), (1303,217,1085), (1307,1089,217), (1319,1099,219), (1321,220,1100), (1327,221,1105), (1361,1134,226),
  (1367,1139,227), (1373,1144,228), (1381,230,1150), (1399,233,1165), (1409,1174,234), (1423,237,1185), (1427,1189,237), (1429,238,1190),
  (1433,1194,238), (1439,1199,239), (1447,241,1205), (1451,1209,241), (1453,242,1210), (1459,243,1215), (1471,245,1225), (1481,1234,246),
  (1483,247,1235), (1487,1239,247), (1489,248,1240), (1493,1244,248), (1499,1249,249), (1511,1259,251), (1523,1269,253), (1531,255,1275),
  (1543,257,1285), (1549,258,1290), (1553,1294,258), (1559,1299,259), (1567,261,1305), (1571,1309,261), (1579,263,1315), (1583,1319,263),
  (1597,266,1330), (1601,1334,266), (1607,1339,267), (1609,268,1340), (1613,1344,268), (1619,1349,269), (1621,270,1350), (1627,271,1355),
  (1637,1364,272), (1657,276,1380), (1663,277,1385), (1667,1389,277), (1669,278,1390), (1693,282,1410), (1697,1414,282), (1699,283,1415),
  (1709,1424,284), (1721,1434,286), (1723,287,1435), (1733,1444,288), (1741,290,1450), (1747,291,1455), (1753,292,1460), (1759,293,1465),
  (1777,296,1480), (1783,297,1485), (1787,1489,297), (1789,298,1490), (1801,300,1500), (1811,1509,301), (1823,1519,303), (1831,305,1525),
  (1847,1539,307), (1861,310,1550), (1867,311,1555), (1871,1559,311), (1873,312,1560), (1877,1564,312), (1879,313,1565), (1889,1574,314),
  (1901,1584,316), (1907,1589,317), (1913,1594,318), (1931,1609,321), (1933,322,1610), (1949,1624,324), (1951,325,1625), (1973,1644,328),
  (1979,1649,329), (1987,331,1655), (1993,332,1660), (1997,1664,332), (1999,333,1665), (2003,1669,333), (2011,335,1675), (2017,336,1680),
  (2027,1689,337), (2029,338,1690), (2039,1699,339), (2053,342,1710), (2063,1719,343), (2069,1724,344), (2081,1734,346), (2083,347,1735),
  (2087,1739,347), (2089,348,1740), (2099,1749,349), (2111,1759,351), (2113,352,1760), (2129,1774,354), (2131,355,1775), (2137,356,1780),
  (2141,1784,356), (2143,357,1785), (2153,1794,358)
]

def seedOk (e : Nat × Nat × Nat) : Bool :=
  Nat.ble 5 e.1 && Nat.ble e.1 cutoff &&
    Nat.blt e.2.1 e.1 && Nat.blt e.2.2 e.1 &&
    Nat.beq (Nat.mod (6 * e.2.1 + 1) e.1) 0 &&
    Nat.beq (Nat.mod (6 * e.2.2 + 5) e.1) 0

def markFourGo {α : Sort u} (L b0 b1 b2 b3 : Nat)
    (k : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → α) :
    List (Nat × Nat × Nat) → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → α :=
  List.rec (motive := fun _ => Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → α)
    (fun c10 c11 c12 c13 c50 c51 c52 c53 => k c10 c11 c12 c13 c50 c51 c52 c53)
    (fun e _ ih c10 c11 c12 c13 c50 c51 c52 c53 =>
      let p := e.1
      let po1 := Nat.sub p e.2.1
      let po5 := Nat.sub p e.2.2
      forceNat (pat2K (Nat.add L p) p) fun st =>
      let r0 := Nat.mod b0 p
      let r1 := Nat.mod b1 p
      let r2 := Nat.mod b2 p
      let r3 := Nat.mod b3 p
      forceNat (Nat.lor c10 (Nat.shiftRight st (Nat.mod (Nat.add r0 po1) p))) fun c10' =>
      forceNat (Nat.lor c11 (Nat.shiftRight st (Nat.mod (Nat.add r1 po1) p))) fun c11' =>
      forceNat (Nat.lor c12 (Nat.shiftRight st (Nat.mod (Nat.add r2 po1) p))) fun c12' =>
      forceNat (Nat.lor c13 (Nat.shiftRight st (Nat.mod (Nat.add r3 po1) p))) fun c13' =>
      forceNat (Nat.lor c50 (Nat.shiftRight st (Nat.mod (Nat.add r0 po5) p))) fun c50' =>
      forceNat (Nat.lor c51 (Nat.shiftRight st (Nat.mod (Nat.add r1 po5) p))) fun c51' =>
      forceNat (Nat.lor c52 (Nat.shiftRight st (Nat.mod (Nat.add r2 po5) p))) fun c52' =>
      forceNat (Nat.lor c53 (Nat.shiftRight st (Nat.mod (Nat.add r3 po5) p))) fun c53' =>
      brk (ih c10' c11' c12' c13' c50' c51' c52' c53'))

def markFour2Branch {α : Sort u} (L b0 : Nat) (seeds : List (Nat × Nat × Nat))
    (k : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → α) : α :=
  let b1 := Nat.add b0 L
  let b2 := Nat.add b1 L
  let b3 := Nat.add b2 L
  markFourGo L b0 b1 b2 b3 k seeds 0 0 0 0 0 0 0 0

def markOneGo {α : Sort u} (L b0 : Nat)
    (k : Nat → Nat → α) : List (Nat × Nat × Nat) → Nat → Nat → α :=
  List.rec (motive := fun _ => Nat → Nat → α)
    (fun c1 c5 => k c1 c5)
    (fun e _ ih c1 c5 =>
      let p := e.1
      let po1 := Nat.sub p e.2.1
      let po5 := Nat.sub p e.2.2
      forceNat (pat2K (Nat.add L p) p) fun st =>
      let r0 := Nat.mod b0 p
      forceNat (Nat.lor c1 (Nat.shiftRight st (Nat.mod (Nat.add r0 po1) p))) fun c1' =>
      forceNat (Nat.lor c5 (Nat.shiftRight st (Nat.mod (Nat.add r0 po5) p))) fun c5' =>
      brk (ih c1' c5'))

def markOne2Branch {α : Sort u} (L b0 : Nat) (seeds : List (Nat × Nat × Nat))
    (k : Nat → Nat → α) : α :=
  markOneGo L b0 k seeds 0 0

def extractSurv (comp start len : Nat) : Nat :=
  let m := Nat.sub (Nat.shiftLeft 1 len) 1
  Nat.xor m (Nat.land (Nat.shiftRight comp start) m)

def rotW (w qp modW x sh : Nat) : Nat :=
  Nat.lor (Nat.land (Nat.shiftLeft x (Nat.mul w sh)) modW) (Nat.shiftRight x (Nat.mul w (Nat.sub qp sh)))

def simdLe64 (hMask aVec bVec : Nat) : Bool :=
  Nat.beq (Nat.land (Nat.sub (Nat.lor bVec hMask) aVec) hMask) hMask

def spMask (w0 w1 d s : Nat) : Nat :=
  let h := Nat.shiftLeft 1 s
  repK (Nat.sub (Nat.sub d 1) s) (Nat.sub (Nat.shiftLeft 1 (Nat.mul w0 h)) 1) (Nat.mul w1 (Nat.mul 2 h))

def buildMasks (w0 w1 d stop : Nat) : Nat → List (Nat × Nat)
  | 0 => []
  | s + 1 =>
    Bool.rec
      (let sh := Nat.mul (Nat.sub w1 w0) (Nat.shiftLeft 1 s)
       forceNat (spMask w0 w1 d s) fun m =>
       (sh, m) :: brk (buildMasks w0 w1 d stop s))
      []
      (Nat.blt s stop)

def spreadList (masks : List (Nat × Nat)) (x : Nat) : Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun acc => acc)
    (fun e _ ih acc =>
      let lo := Nat.land acc e.2
      let hi := Nat.xor acc lo
      forceNat (Nat.lor lo (Nat.shiftLeft hi e.1)) fun acc' =>
      brk (ih acc')) masks x

def SpreadState (w0 w1 d s bits acc : Nat) : Prop :=
  ∀ i : Nat, acc.testBit i = true ↔
    ∃ q < 2 ^ (d - s), ∃ r < w0 * 2 ^ s,
      i = w1 * 2 ^ s * q + r ∧ bits.testBit (w0 * 2 ^ s * q + r) = true

def masks13to64_16 : List (Nat × Nat) := buildMasks 13 64 4 0 4

def expand13to64 (m64 : List (Nat × Nat)) (v : Nat) : Nat := spreadList m64 v

def c8_13 : Nat := 0x1001001001001001001001

def m8_13 : Nat := 0x80040020010008004002001

def mask8_13 (d : Nat) : Nat := repK (Nat.sub d 3) m8_13 104

def split4Step (step w mask x : Nat) : Nat :=
  let c0 := Nat.land x mask
  let c1 := Nat.shiftLeft (Nat.land (Nat.shiftRight x w) mask) step
  let c2 := Nat.shiftLeft (Nat.land (Nat.shiftRight x (Nat.mul 2 w)) mask) (Nat.mul 2 step)
  let c3 := Nat.shiftLeft (Nat.shiftRight x (Nat.mul 3 w)) (Nat.mul 3 step)
  Nat.lor (Nat.lor c0 c1) (Nat.lor c2 c3)

def spread16_noC4k (m16k m4k1 c512 m512 c64 m64m c8 m8 mask16 x : Nat) : Nat :=
  let g0 := split4Step 53248 4096 m4k1 (Nat.land x m16k)
  let g1 := Nat.shiftLeft (split4Step 53248 4096 m4k1 (Nat.land (Nat.shiftRight x 16384) m16k)) 212992
  let g2 := Nat.shiftLeft (split4Step 53248 4096 m4k1 (Nat.land (Nat.shiftRight x 32768) m16k)) 425984
  let g3 := Nat.shiftLeft (split4Step 53248 4096 m4k1 (Nat.shiftRight x 49152)) 638976
  forceNat (Nat.lor (Nat.lor g0 g1) (Nat.lor g2 g3)) fun a1 =>
  forceNat (Nat.land (Nat.mul a1 c512) m512) fun a2 =>
  forceNat (Nat.land (Nat.mul a2 c64) m64m) fun a3 =>
  forceNat (Nat.land (Nat.mul a3 c8) m8) fun a4 =>
  Nat.land (Nat.mul a4 c8_13) mask16

def repNBits : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _ => 0
  | k + 1, n, x, s =>
    let half := repNBits k (Nat.div n 2) (Nat.add x (Nat.shiftLeft x s)) (Nat.add s s)
    if Nat.beq (Nat.mod n 2) 1 then Nat.add x (Nat.shiftLeft half s) else half

structure Expand2754Ctx where
  c0 : Nat
  m0 : Nat
  c1 : Nat
  m1 : Nat
  c2 : Nat
  m2 : Nat
  c3 : Nat
  m3 : Nat
  c4 : Nat
  m4 : Nat

def mkExpand2754Ctx : Expand2754Ctx :=
  ⟨Nat.add 1 (Nat.shiftLeft 1 4131),
   repNBits 6 34 (Nat.sub (Nat.shiftLeft 1 1053) 1) 5184,
   Nat.add (Nat.add 1 (Nat.shiftLeft 1 1377)) (Nat.shiftLeft 1 2754),
   repNBits 7 102 (Nat.sub (Nat.shiftLeft 1 351) 1) 1728,
   Nat.add (Nat.add 1 (Nat.shiftLeft 1 459)) (Nat.shiftLeft 1 918),
   repNBits 9 306 (Nat.sub (Nat.shiftLeft 1 117) 1) 576,
   Nat.add (Nat.add 1 (Nat.shiftLeft 1 153)) (Nat.shiftLeft 1 306),
   repNBits 10 918 (Nat.sub (Nat.shiftLeft 1 39) 1) 192,
   Nat.add (Nat.add 1 (Nat.shiftLeft 1 51)) (Nat.shiftLeft 1 102),
   repNBits 12 2754 (Nat.sub (Nat.shiftLeft 1 13) 1) 64⟩

def v4_expandSuper2754 (ctx : Expand2754Ctx) (v : Nat) : Nat :=
  forceNat (Nat.land (Nat.mul v ctx.c0) ctx.m0) fun a0 =>
  forceNat (Nat.land (Nat.mul a0 ctx.c1) ctx.m1) fun a1 =>
  forceNat (Nat.land (Nat.mul a1 ctx.c2) ctx.m2) fun a2 =>
  forceNat (Nat.land (Nat.mul a2 ctx.c3) ctx.m3) fun a3 =>
  Nat.land (Nat.mul a3 ctx.c4) ctx.m4

structure MaxModLeaf where
  Q : Nat
  phi : Nat
  H : Nat
  isComb : Bool
  sh5 : Nat
  bin1 : Nat
  off1 : Nat
  bin5 : Nat
  off5 : Nat
  deriving DecidableEq

structure SliceSpec where
  Q : Nat
  phi : Nat
  H : Nat
  kind : Nat
  sh5 : Nat
  bin : Nat
  off : Nat
  deriving DecidableEq

def SliceSpec.slotBase (sl : SliceSpec) : Nat := 162 * sl.bin + sl.off
def SliceSpec.bitPos13 (sl : SliceSpec) : Nat := 10368 * sl.bin + 13 * sl.off

def leafSlices (lf : MaxModLeaf) : List SliceSpec :=
  if lf.isComb then [⟨lf.Q, lf.phi, lf.H, 0, lf.sh5, lf.bin1, lf.off1⟩]
  else [⟨lf.Q, lf.phi, lf.H, 1, 0, lf.bin1, lf.off1⟩, ⟨lf.Q, lf.phi, lf.H, 2, 0, lf.bin5, lf.off5⟩]

def maxModLeaves : List MaxModLeaf := [
  ⟨37, 36, 37, true, 13, 11, 119, 0, 0⟩,
  ⟨39, 24, 13, false, 0, 16, 28, 16, 41⟩,
  ⟨41, 40, 41, true, 28, 11, 0, 0, 0⟩,
  ⟨43, 42, 43, true, 15, 10, 90, 0, 0⟩,
  ⟨45, 24, 15, false, 0, 15, 130, 15, 145⟩,
  ⟨47, 46, 47, true, 32, 9, 99, 0, 0⟩,
  ⟨49, 42, 49, true, 17, 9, 50, 0, 0⟩,
  ⟨51, 32, 17, false, 0, 15, 80, 15, 97⟩,
  ⟨53, 52, 53, true, 36, 8, 55, 0, 0⟩,
  ⟨55, 40, 55, true, 19, 8, 0, 0, 0⟩,
  ⟨56, 24, 28, true, 10, 14, 0, 0, 0⟩,
  ⟨57, 36, 19, false, 0, 15, 42, 15, 61⟩,
  ⟨59, 58, 59, true, 40, 0, 103, 0, 0⟩,
  ⟨60, 16, 10, false, 0, 16, 78, 16, 88⟩,
  ⟨61, 60, 61, true, 21, 1, 101, 0, 0⟩,
  ⟨63, 36, 21, false, 0, 15, 0, 15, 21⟩,
  ⟨64, 32, 32, true, 22, 13, 33, 0, 0⟩,
  ⟨65, 48, 65, true, 44, 2, 97, 0, 0⟩,
  ⟨67, 66, 67, true, 23, 3, 95, 0, 0⟩,
  ⟨68, 32, 34, true, 12, 12, 70, 0, 0⟩,
  ⟨69, 44, 23, false, 0, 14, 107, 14, 130⟩,
  ⟨71, 70, 71, true, 48, 4, 91, 0, 0⟩,
  ⟨72, 24, 12, false, 0, 16, 54, 16, 66⟩,
  ⟨73, 72, 73, true, 25, 5, 89, 0, 0⟩,
  ⟨75, 40, 25, false, 0, 12, 137, 14, 82⟩,
  ⟨76, 36, 38, true, 26, 11, 81, 0, 0⟩,
  ⟨77, 60, 77, true, 52, 6, 85, 0, 0⟩,
  ⟨79, 78, 79, true, 27, 7, 83, 0, 0⟩,
  ⟨80, 32, 40, true, 14, 11, 41, 0, 0⟩,
  ⟨81, 54, 27, false, 0, 14, 28, 14, 55⟩,
  ⟨83, 82, 83, true, 56, 7, 0, 0, 0⟩,
  ⟨84, 24, 14, false, 0, 16, 0, 16, 14⟩,
  ⟨85, 64, 85, true, 29, 6, 0, 0, 0⟩,
  ⟨87, 56, 29, false, 0, 10, 133, 13, 127⟩,
  ⟨88, 40, 44, true, 30, 10, 46, 0, 0⟩,
  ⟨89, 88, 89, true, 60, 5, 0, 0, 0⟩,
  ⟨91, 72, 91, true, 31, 4, 0, 0, 0⟩,
  ⟨92, 44, 46, true, 16, 10, 0, 0, 0⟩,
  ⟨93, 60, 31, false, 0, 13, 65, 13, 96⟩,
  ⟨95, 72, 95, true, 64, 3, 0, 0, 0⟩,
  ⟨96, 32, 16, false, 0, 9, 146, 15, 114⟩,
  ⟨97, 96, 97, true, 33, 2, 0, 0, 0⟩,
  ⟨99, 60, 33, false, 0, 12, 104, 13, 0⟩,
  ⟨100, 40, 50, true, 34, 9, 0, 0, 0⟩,
  ⟨101, 100, 101, true, 68, 1, 0, 0, 0⟩,
  ⟨103, 102, 103, true, 35, 0, 0, 0, 0⟩,
  ⟨104, 48, 52, true, 18, 8, 108, 0, 0⟩,
  ⟨105, 48, 35, false, 0, 12, 0, 12, 35⟩
]

def sliceList : List SliceSpec := maxModLeaves.flatMap leafSlices

inductive RemTree where
  | leaf (lf : MaxModLeaf) (m : Nat)
  | node (m : Nat) (l r : RemTree)

def RemTree.modVal : RemTree → Nat
  | .leaf _ m => m
  | .node m _ _ => m

def RemTree.leaves : RemTree → List MaxModLeaf
  | .leaf lf _ => [lf]
  | .node _ l r => l.leaves ++ r.leaves

def RemTree.wf : RemTree → Prop
  | .leaf lf m => m = 2 ^ (13 * lf.H) - 1
  | .node m l r => l.modVal ∣ m ∧ r.modVal ∣ m ∧ l.wf ∧ r.wf

def RemTree.evalAccum (kStart : Nat) : RemTree → Nat → Nat → Nat → Nat
  | .leaf lf m, x1, x5, acc =>
    let sh := Nat.mod kStart lf.H
    forceNat (Nat.mod x1 m) fun u1 =>
    forceNat (Nat.mod x5 m) fun u5 =>
    if lf.isComb then
      forceNat (Nat.add u1 (rotW 13 lf.H m u5 lf.sh5)) fun vc =>
      forceNat (rotW 13 lf.H m vc sh) fun vr =>
      Nat.add acc (Nat.shiftLeft vr (Nat.add (Nat.mul 10368 lf.bin1) (Nat.mul 13 lf.off1)))
    else
      forceNat (rotW 13 lf.H m u1 sh) fun vr1 =>
      forceNat (rotW 13 lf.H m u5 sh) fun vr5 =>
      forceNat (Nat.add acc (Nat.shiftLeft vr1 (Nat.add (Nat.mul 10368 lf.bin1) (Nat.mul 13 lf.off1)))) fun acc1 =>
      Nat.add acc1 (Nat.shiftLeft vr5 (Nat.add (Nat.mul 10368 lf.bin5) (Nat.mul 13 lf.off5)))
  | .node m l r, x1, x5, acc =>
    forceNat (Nat.mod x1 m) fun y1 =>
    forceNat (Nat.mod x5 m) fun y5 =>
    let acc1 := l.evalAccum kStart y1 y5 acc
    r.evalAccum kStart y1 y5 acc1

def mkRemTreeGo : Nat → List MaxModLeaf → RemTree
  | _, [] => .leaf ⟨0, 0, 0, false, 0, 0, 0, 0, 0⟩ 0
  | 0, lf :: _ => .leaf lf (Nat.sub (Nat.shiftLeft 1 (Nat.mul 13 lf.H)) 1)
  | _, [lf] => .leaf lf (Nat.sub (Nat.shiftLeft 1 (Nat.mul 13 lf.H)) 1)
  | fuel + 1, xs =>
    let half := Nat.div xs.length 2
    let l := mkRemTreeGo fuel (xs.take half)
    let r := mkRemTreeGo fuel (xs.drop half)
    .node (Nat.mul l.modVal r.modVal) l r

def mkRemTree (xs : List MaxModLeaf) : RemTree := mkRemTreeGo 8 xs

structure SuperState where
  lo : Nat
  hi : Nat

def leSuper28 (h64 maskTop5 : Nat) (sAct cp : SuperState) : Bool :=
  Nat.beq (Nat.shiftRight cp.lo 176256) 0 &&
  Nat.beq (Nat.shiftRight cp.hi 176256) 0 &&
  Nat.beq (Nat.land cp.lo maskTop5) 0 &&
  Nat.beq (Nat.land cp.hi maskTop5) 0 &&
  simdLe64 h64 cp.lo sAct.lo &&
  simdLe64 h64 sAct.hi cp.hi

def decodeSliceGapGo (bLo bGap : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Nat × Nat
  | 0, _, _, _, accLo, accHi => (accLo, accHi)
  | r + 1, dL, dG, sh, accLo, accHi =>
    let dl := Nat.land dL 65535
    let dg := Nat.land dG 63
    Bool.rec
      (let vLo := Nat.add bLo dl
       let vHi := Nat.add vLo (Nat.add bGap dg)
       decodeSliceGapGo bLo bGap r (Nat.shiftRight dL 16) (Nat.shiftRight dG 6) (Nat.add sh 64)
         (Nat.add accLo (Nat.shiftLeft vLo (Nat.add sh 28)))
         (Nat.add accHi (Nat.shiftLeft vHi (Nat.add sh 28))))
      (decodeSliceGapGo bLo bGap r (Nat.shiftRight dL 16) (Nat.shiftRight dG 6) (Nat.add sh 64) accLo accHi)
      (Nat.beq dl 65535)

def decodeSuperCPGo : List SliceSpec → List (Nat × Nat) → Nat → Nat → Nat → Nat → SuperState
  | [], _, _, _, accLo, accHi => ⟨accLo, accHi⟩
  | sl :: sls, (bLo, bGap) :: bs, dLo, dGap, accLo, accHi =>
    let bits16 := Nat.mul 16 sl.H
    let bits6 := Nat.mul 6 sl.H
    let m16 := Nat.sub (Nat.shiftLeft 1 bits16) 1
    let m6 := Nat.sub (Nat.shiftLeft 1 bits6) 1
    let (cLo, cHi) := decodeSliceGapGo bLo bGap sl.H (Nat.land dLo m16) (Nat.land dGap m6) 0 0 0
    let sh := Nat.mul 64 sl.slotBase
    decodeSuperCPGo sls bs (Nat.shiftRight dLo bits16) (Nat.shiftRight dGap bits6)
      (Nat.add accLo (Nat.shiftLeft cLo sh))
      (Nat.add accHi (Nat.shiftLeft cHi sh))
  | _, _, _, _, accLo, accHi => ⟨accLo, accHi⟩

def decodeSuperCP (bases : List (Nat × Nat)) (dLo dGap : Nat) : SuperState :=
  decodeSuperCPGo sliceList bases dLo dGap 0 0

def decodeSliceDeltaGo (bDLo bDGap : Nat) : Nat → Nat → Nat → Nat → Nat → Nat × Nat
  | 0, _, _, accLo, accHi => (accLo, accHi)
  | r + 1, dP, sh, accLo, accHi =>
    let w := Nat.land dP 65535
    let dl := Nat.land w 16383
    let dg := Nat.shiftRight w 14
    Bool.rec
      (let vDLo := Nat.add bDLo dl
       let vDHi := Nat.add vDLo (Nat.add bDGap dg)
       decodeSliceDeltaGo bDLo bDGap r (Nat.shiftRight dP 16) (Nat.add sh 64)
         (Nat.add accLo (Nat.shiftLeft vDLo (Nat.add sh 28)))
         (Nat.add accHi (Nat.shiftLeft vDHi (Nat.add sh 28))))
      (decodeSliceDeltaGo bDLo bDGap r (Nat.shiftRight dP 16) (Nat.add sh 64) accLo accHi)
      (Nat.beq dl 16383)

def decodeSuperCPDeltaGo : List SliceSpec → List (Nat × Nat) → Nat → Nat → Nat → SuperState
  | [], _, _, accLo, accHi => ⟨accLo, accHi⟩
  | sl :: sls, (bDLo, bDGap) :: bs, dPack, accLo, accHi =>
    let bits16 := Nat.mul 16 sl.H
    let m16 := Nat.sub (Nat.shiftLeft 1 bits16) 1
    let (cLo, cHi) := decodeSliceDeltaGo bDLo bDGap sl.H (Nat.land dPack m16) 0 0 0
    let sh := Nat.mul 64 sl.slotBase
    decodeSuperCPDeltaGo sls bs (Nat.shiftRight dPack bits16)
      (Nat.add accLo (Nat.shiftLeft cLo sh))
      (Nat.add accHi (Nat.shiftLeft cHi sh))
  | _, _, _, accLo, accHi => ⟨accLo, accHi⟩

def decodeSuperCPDelta (prev : SuperState) (bases : List (Nat × Nat)) (dPack : Nat) : SuperState :=
  decodeSuperCPDeltaGo sliceList bases dPack prev.lo prev.hi

def v4_accumSuperP {α : Sort u} (ctx : Expand2754Ctx) (rt : RemTree) (maskTop5 : Nat)
    (kStart len p1 p5 : Nat) (st : SuperState) (k : SuperState → Bool → α) : α :=
  let a := Nat.max (Nat.mul 6 kStart) 2161
  let b := Nat.add (Nat.mul 6 (Nat.sub (Nat.add kStart len) 1)) 5
  forceNat (ryLogLo a) fun llo =>
  forceNat (ryLogHi b) fun lhi =>
  forceNat (rt.evalAccum kStart p1 p5 0) fun vAll =>
  forceNat (v4_expandSuper2754 ctx vAll) fun cAll =>
  forceNat (Nat.add st.lo (Nat.mul cAll llo)) fun lo' =>
  forceNat (Nat.add st.hi (Nat.mul cAll lhi)) fun hi' =>
  let ok := Nat.beq (Nat.land lo' maskTop5) 0 && Nat.beq (Nat.land hi' maskTop5) 0
  k ⟨lo', hi'⟩ ok

def budRTbl : Nat := 0x4fd5082d35000000000000022cea0c2af20000000000000000000000000000000000000064750827f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000032f89102dcb0000000000000000000000000000000000000000000000000000000000000231e71431b7000000000000000000000000000000000000032d330c2b130000000000000000000000000000000000000000000000000000000000000237e11034f800000000000003305f0c2edc0000000000000000000000000000000000000236321033f40000000000000330ad0c2d9d0000000000000000000000000000000000000436271435f5000000000000014a8f083193000000000000062ff30c2d4700000000000002310b102a91000000000000005b17082edb000000000000000000000000000000000000063fef0c3ace00000000000000621d084b7d0000000000000333910c30b50000000000000143370834a9000000000000023a8d14380500000000000000000000000000000000000004385b10337b000000000000000000000000000000000000033c44143c220000000000000437800c32a80000000000000338610c34b0000000000000000000000000000000000000033ea80c39fb0000000000000236d614368e000000000000006dcd0832c8000000000000015f12083bda000000000000024c890c4b5300000000000000000000000000000000000001539e10405700000000000004375710358f000000000000064b58104b26000000000000015631084425000000000000036caa0c635900000000000001cedb0687b2000000000000000000000000

def budRParams (phi : Nat) : Nat × Nat × Nat × Nat :=
  let w := Nat.shiftRight budRTbl (Nat.mul 48 phi)
  (Nat.land w 65535, Nat.land (Nat.shiftRight w 16) 255,
   Nat.land (Nat.shiftRight w 24) 65535, Nat.land (Nat.shiftRight w 40) 255)

def budRFor (phi j : Nat) : Nat :=
  let (b0, s1, b1, s2) := budRParams phi
  bud2P b0 s1 b1 s2 j

def ryBoundsSub (sD jj phi : Nat) : Nat × Nat :=
  let bud := budRFor phi (Nat.div jj sD)
  let mDS := Nat.mul (Nat.mul sD sD) mDen
  let den := Nat.mul phi mDS
  let num := Nat.add (Nat.mul (knotSub sD jj) mDS) (mNumSub sD jj)
  let cLo := Nat.div (Nat.shiftLeft num 28) den
  let bSc := Nat.shiftLeft bud 28
  (Nat.sub (Nat.add cLo 1) bSc, Nat.add cLo bSc)

def copUnitSlot (q qp branch : Nat) : Nat :=
  slotSumPure 64 qp (fun r => if Nat.beq (Nat.gcd (Nat.mod (Nat.add (Nat.mul 6 r) branch) q) q) 1 then 1 else 0)

def copFullSlot (q qp branch : Nat) : Nat :=
  slotSumPure 64 qp (fun r => if Nat.beq (Nat.gcd (Nat.mod (Nat.add (Nat.mul 6 r) branch) q) q) 1 then Nat.sub (Nat.shiftLeft 1 64) 1 else 0)

def fold64Go (bits mask : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | k + 1, v, acc =>
    forceNat (Nat.shiftRight v bits) fun v' =>
    forceNat (Nat.add acc (Nat.land v mask)) fun acc' =>
    fold64Go bits mask k v' acc'

def fold64 (d m v : Nat) : Nat :=
  let bits := Nat.mul 64 d
  fold64Go bits (Nat.sub (Nat.shiftLeft 1 bits) 1) m v 0

def modPeriod (q : Nat) : Nat :=
  if q % 3 = 0 then (if q % 2 = 1 then q / 3 else q / 6)
  else (if q % 2 = 1 then q else q / 2)

def modIsComb (q : Nat) : Bool := !Nat.beq (Nat.mod q 3) 0

def modSh5 (q : Nat) : Nat :=
  if q % 3 = 0 then 0
  else
    let H := modPeriod q
    match (List.range H).find? (fun s => Nat.beq (Nat.mod (6 * s + 1) q) (Nat.mod 5 q)) with
    | some s => s
    | none => 0

def modStepDiv (q : Nat) : Nat :=
  match q with
  | 3 | 4 => 16
  | 5 | 8 | 12 => 4
  | 7 | 9 | 15 | 16 | 20 | 24 => 2
  | _ => 1

def all78Mods : List Nat :=
  (List.range 106).filter fun q => Nat.ble 3 q && (Nat.beq (Nat.mod q 2) 1 || Nat.beq (Nat.mod q 4) 0)

structure NonMaxDesc where
  q : Nat
  phi : Nat
  Hq : Nat
  isComb : Bool
  sh5 : Nat
  P : Nat
  Hp : Nat
  pComb : Bool
  m : Nat
  bin1 : Nat
  off1 : Nat
  bin5 : Nat
  off5 : Nat

def nonMaxList : List NonMaxDesc := [
  ⟨3, 2, 1, false, 0, 60, 10, false, 10, 16, 78, 16, 88⟩,
  ⟨4, 2, 2, true, 0, 60, 10, false, 5, 16, 78, 16, 88⟩,
  ⟨5, 4, 5, true, 4, 60, 10, false, 2, 16, 78, 16, 88⟩,
  ⟨7, 6, 7, true, 3, 84, 14, false, 2, 16, 0, 16, 14⟩,
  ⟨8, 4, 4, true, 2, 72, 12, false, 3, 16, 54, 16, 66⟩,
  ⟨9, 6, 3, false, 0, 72, 12, false, 4, 16, 54, 16, 66⟩,
  ⟨11, 10, 11, true, 8, 99, 33, false, 3, 12, 104, 13, 0⟩,
  ⟨12, 4, 2, false, 0, 60, 10, false, 5, 16, 78, 16, 88⟩,
  ⟨13, 12, 13, true, 5, 39, 13, false, 1, 16, 28, 16, 41⟩,
  ⟨15, 8, 5, false, 0, 60, 10, false, 2, 16, 78, 16, 88⟩,
  ⟨16, 8, 8, true, 6, 96, 16, false, 2, 9, 146, 15, 114⟩,
  ⟨17, 16, 17, true, 12, 51, 17, false, 1, 15, 80, 15, 97⟩,
  ⟨19, 18, 19, true, 7, 57, 19, false, 1, 15, 42, 15, 61⟩,
  ⟨20, 8, 10, true, 4, 60, 10, false, 1, 16, 78, 16, 88⟩,
  ⟨21, 12, 7, false, 0, 84, 14, false, 2, 16, 0, 16, 14⟩,
  ⟨23, 22, 23, true, 16, 69, 23, false, 1, 14, 107, 14, 130⟩,
  ⟨24, 8, 4, false, 0, 72, 12, false, 3, 16, 54, 16, 66⟩,
  ⟨25, 20, 25, true, 9, 75, 25, false, 1, 12, 137, 14, 82⟩,
  ⟨27, 18, 9, false, 0, 81, 27, false, 3, 14, 28, 14, 55⟩,
  ⟨28, 12, 14, true, 10, 84, 14, false, 1, 16, 0, 16, 14⟩,
  ⟨29, 28, 29, true, 20, 87, 29, false, 1, 10, 133, 13, 127⟩,
  ⟨31, 30, 31, true, 11, 93, 31, false, 1, 13, 65, 13, 96⟩,
  ⟨32, 16, 16, true, 6, 96, 16, false, 1, 9, 146, 15, 114⟩,
  ⟨33, 20, 11, false, 0, 99, 33, false, 3, 12, 104, 13, 0⟩,
  ⟨35, 24, 35, true, 24, 105, 35, false, 1, 12, 0, 12, 35⟩,
  ⟨36, 12, 6, false, 0, 72, 12, false, 2, 16, 54, 16, 66⟩,
  ⟨40, 16, 20, true, 14, 80, 40, true, 2, 11, 41, 0, 0⟩,
  ⟨44, 20, 22, true, 8, 88, 44, true, 2, 10, 46, 0, 0⟩,
  ⟨48, 16, 8, false, 0, 96, 16, false, 2, 9, 146, 15, 114⟩,
  ⟨52, 24, 26, true, 18, 104, 52, true, 2, 8, 108, 0, 0⟩
]

def maxPhis : List Nat := [16, 24, 32, 36, 40, 42, 44, 46, 48, 52, 54, 56, 58, 60, 64, 66, 70, 72, 78, 82, 88, 96, 100, 102]

def sliceBranch (sl : SliceSpec) : Nat := if sl.kind = 2 then 5 else 1

def sliceCopUnitAt (sl : SliceSpec) : Nat :=
  Nat.shiftLeft (copUnitSlot sl.Q sl.H (sliceBranch sl)) (Nat.mul 64 sl.slotBase)

def sliceCopFullAt (sl : SliceSpec) : Nat :=
  Nat.shiftLeft (copFullSlot sl.Q sl.H (sliceBranch sl)) (Nat.mul 64 sl.slotBase)

structure NonMaxPre where
  nm : NonMaxDesc
  h64 : Nat
  mod64 : Nat
  maskHp : Nat
  copU1 : Nat
  copF1 : Nat
  copU5 : Nat
  copF5 : Nat

def mkNonMaxPre (nm : NonMaxDesc) : NonMaxPre :=
  ⟨nm, simdH64 nm.Hq, Nat.sub (Nat.shiftLeft 1 (Nat.mul 64 nm.Hq)) 1,
   Nat.sub (Nat.shiftLeft 1 (Nat.mul 64 nm.Hp)) 1,
   copUnitSlot nm.q nm.Hq 1, copFullSlot nm.q nm.Hq 1,
   copUnitSlot nm.q nm.Hq 5, copFullSlot nm.q nm.Hq 5⟩

structure KnotCheckCtx where
  h64_2754 : Nat
  maskTop5 : Nat
  copFullAll : Nat
  maxPhiMasks : List (Nat × Nat)
  nmPre : List NonMaxPre

def mkKnotCheckCtx : KnotCheckCtx :=
  let h64 := repNBits 12 2754 (Nat.shiftLeft 1 63) 64
  let m5 := repNBits 12 2754 (Nat.mul 31 (Nat.shiftLeft 1 59)) 64
  let full := sliceList.foldl (fun acc sl => Nat.add acc (sliceCopFullAt sl)) 0
  let pMasks := maxPhis.map fun phi =>
    (phi, (sliceList.filter (fun sl => Nat.beq sl.phi phi)).foldl
      (fun acc sl => Nat.add acc (sliceCopUnitAt sl)) 0)
  ⟨h64, m5, full, pMasks, nonMaxList.map mkNonMaxPre⟩

def slicePhiStep (j : Nat) (acc : Nat × Nat × Bool) (e : Nat × Nat) : Nat × Nat × Bool :=
  let b := ryBoundsSub 1 j e.1
  forceNat b.1 fun b1 =>
  forceNat b.2 fun b2 =>
  forceNat (Nat.add acc.1 (Nat.mul b1 e.2)) fun lo' =>
  forceNat (Nat.add acc.2.1 (Nat.mul b2 e.2)) fun hi' =>
  (lo', hi', acc.2.2 && Nat.blt b2 (Nat.shiftLeft 1 63))

def sliceSlotBound (s : SuperState) (j : Nat) (ctx : KnotCheckCtx) : Bool :=
  let res := ctx.maxPhiMasks.foldl (slicePhiStep j) (0, 0, true)
  res.2.2 &&
    simdLe64 ctx.h64_2754 res.1 (Nat.land s.lo ctx.copFullAll) &&
    simdLe64 ctx.h64_2754 (Nat.land s.hi ctx.copFullAll) res.2.1

def splitBins8to16 (vec : Nat) : (Nat → Nat) :=
  let top := Nat.shiftRight vec 82944
  let m1 := Nat.sub (Nat.shiftLeft 1 10368) 1
  let m4 := Nat.sub (Nat.shiftLeft 1 41472) 1
  let lo4 := Nat.land top m4
  let hi5 := Nat.shiftRight top 41472
  let m2 := Nat.sub (Nat.shiftLeft 1 20736) 1
  let b89 := Nat.land lo4 m2
  let b1011 := Nat.shiftRight lo4 20736
  let b1213 := Nat.land hi5 m2
  let b1416 := Nat.shiftRight hi5 20736
  let b8 := Nat.land b89 m1
  let b9 := Nat.shiftRight b89 10368
  let b10 := Nat.land b1011 m1
  let b11 := Nat.shiftRight b1011 10368
  let b12 := Nat.land b1213 m1
  let b13 := Nat.shiftRight b1213 10368
  let b14 := Nat.land b1416 m1
  let b1516 := Nat.shiftRight b1416 10368
  let b15 := Nat.land b1516 m1
  let b16 := Nat.shiftRight b1516 10368
  fun b =>
    match b with
    | 8 => b8 | 9 => b9 | 10 => b10 | 11 => b11
    | 12 => b12 | 13 => b13 | 14 => b14 | 15 => b15 | _ => b16

def checkOneNonMax (j : Nat) (binsLo binsHi : Nat → Nat) (p : NonMaxPre) : Bool :=
  let nm := p.nm
  let (loB, hiB) := ryBoundsSub 1 j nm.phi
  if Nat.blt hiB (Nat.shiftLeft 1 63) then
    let sh1 := Nat.mul 64 nm.off1
    let lo1p := Nat.land (Nat.shiftRight (binsLo nm.bin1) sh1) p.maskHp
    let hi1p := Nat.land (Nat.shiftRight (binsHi nm.bin1) sh1) p.maskHp
    let lo1 := fold64 nm.Hq nm.m lo1p
    let hi1 := fold64 nm.Hq nm.m hi1p
    if nm.pComb then
      simdLe64 p.h64 (Nat.mul loB p.copU1) (Nat.land lo1 p.copF1) &&
      simdLe64 p.h64 (Nat.land hi1 p.copF1) (Nat.mul hiB p.copU1)
    else
      let sh5 := Nat.mul 64 nm.off5
      let lo5p := Nat.land (Nat.shiftRight (binsLo nm.bin5) sh5) p.maskHp
      let hi5p := Nat.land (Nat.shiftRight (binsHi nm.bin5) sh5) p.maskHp
      let lo5 := fold64 nm.Hq nm.m lo5p
      let hi5 := fold64 nm.Hq nm.m hi5p
      if nm.isComb then
        let loC := Nat.add lo1 (rotW 64 nm.Hq p.mod64 lo5 nm.sh5)
        let hiC := Nat.add hi1 (rotW 64 nm.Hq p.mod64 hi5 nm.sh5)
        simdLe64 p.h64 (Nat.mul loB p.copU1) (Nat.land loC p.copF1) &&
        simdLe64 p.h64 (Nat.land hiC p.copF1) (Nat.mul hiB p.copU1)
      else
        simdLe64 p.h64 (Nat.mul loB p.copU1) (Nat.land lo1 p.copF1) &&
        simdLe64 p.h64 (Nat.land hi1 p.copF1) (Nat.mul hiB p.copU1) &&
        simdLe64 p.h64 (Nat.mul loB p.copU5) (Nat.land lo5 p.copF5) &&
        simdLe64 p.h64 (Nat.land hi5 p.copF5) (Nat.mul hiB p.copU5)
  else false

structure Bins8to16 where
  b8 : Nat
  b9 : Nat
  b10 : Nat
  b11 : Nat
  b12 : Nat
  b13 : Nat
  b14 : Nat
  b15 : Nat
  b16 : Nat

def Bins8to16.get (bs : Bins8to16) (b : Nat) : Nat :=
  match b with
  | 8 => bs.b8 | 9 => bs.b9 | 10 => bs.b10 | 11 => bs.b11
  | 12 => bs.b12 | 13 => bs.b13 | 14 => bs.b14 | 15 => bs.b15 | _ => bs.b16

def withBins8to16 {α : Sort u} (vec : Nat) (k : (Nat → Nat) → α) : α :=
  forceNat (Nat.shiftRight vec 82944) fun top =>
  let m1 := Nat.sub (Nat.shiftLeft 1 10368) 1
  let m4 := Nat.sub (Nat.shiftLeft 1 41472) 1
  let m2 := Nat.sub (Nat.shiftLeft 1 20736) 1
  forceNat (Nat.land top m4) fun lo4 =>
  forceNat (Nat.shiftRight top 41472) fun hi5 =>
  forceNat (Nat.land lo4 m2) fun b89 =>
  forceNat (Nat.shiftRight lo4 20736) fun b1011 =>
  forceNat (Nat.land hi5 m2) fun b1213 =>
  forceNat (Nat.shiftRight hi5 20736) fun b1416 =>
  forceNat (Nat.land b89 m1) fun b8 =>
  forceNat (Nat.shiftRight b89 10368) fun b9 =>
  forceNat (Nat.land b1011 m1) fun b10 =>
  forceNat (Nat.shiftRight b1011 10368) fun b11 =>
  forceNat (Nat.land b1213 m1) fun b12 =>
  forceNat (Nat.shiftRight b1213 10368) fun b13 =>
  forceNat (Nat.land b1416 m1) fun b14 =>
  forceNat (Nat.shiftRight b1416 10368) fun b1516 =>
  forceNat (Nat.land b1516 m1) fun b15 =>
  forceNat (Nat.shiftRight b1516 10368) fun b16 =>
  k (Bins8to16.get ⟨b8, b9, b10, b11, b12, b13, b14, b15, b16⟩)

def checkKnotSuper (ctx : KnotCheckCtx) (j : Nat) (s : SuperState) : Bool :=
  if sliceSlotBound s j ctx then
    withBins8to16 s.lo fun binsLo =>
    withBins8to16 s.hi fun binsHi =>
    ctx.nmPre.all (checkOneNonMax j binsLo binsHi)
  else false

structure SubModCheck where
  q : Nat
  phi : Nat
  Hq : Nat
  m : Nat
  isComb : Bool
  sh5 : Nat
  h64 : Nat
  mod64 : Nat
  copU1 : Nat
  copF1 : Nat
  copU5 : Nat
  copF5 : Nat

def mkSubModCheck (q H : Nat) : SubModCheck :=
  let Hq := modPeriod q
  let m := H / Hq
  let isComb := modIsComb q
  let sh5 := modSh5 q
  ⟨q, totientFast q, Hq, m, isComb, sh5, simdH64 Hq,
   Nat.sub (Nat.shiftLeft 1 (Nat.mul 64 Hq)) 1,
   copUnitSlot q Hq 1, copFullSlot q Hq 1,
   copUnitSlot q Hq 5, copFullSlot q Hq 5⟩

structure SubGroupDesc where
  dLog : Nat
  sD : Nat
  H : Nat
  P : Nat
  Hp : Nat
  mInit : Nat
  bin1 : Nat
  off1 : Nat
  bin5 : Nat
  off5 : Nat
  qs : List Nat

def subGroupDescs : List SubGroupDesc := [
  ⟨4, 16, 2, 60, 10, 5, 16, 78, 16, 88, [3, 4]⟩,
  ⟨2, 4, 4, 72, 12, 3, 16, 54, 16, 66, [8]⟩,
  ⟨2, 4, 10, 60, 10, 1, 16, 78, 16, 88, [5, 12]⟩,
  ⟨1, 2, 10, 60, 10, 1, 16, 78, 16, 88, [15, 20]⟩,
  ⟨1, 2, 12, 72, 12, 1, 16, 54, 16, 66, [9, 24]⟩,
  ⟨1, 2, 14, 84, 14, 1, 16, 0, 16, 14, [7]⟩,
  ⟨1, 2, 16, 96, 16, 1, 9, 146, 15, 114, [16]⟩
]

structure SubGroupPre where
  g : SubGroupDesc
  m13 : Nat
  maskHp : Nat
  checks : List SubModCheck

def mkSubGroupPre (g : SubGroupDesc) : SubGroupPre :=
  ⟨g, Nat.sub (Nat.shiftLeft 1 (Nat.mul 13 g.H)) 1,
   Nat.sub (Nat.shiftLeft 1 (Nat.mul 64 g.Hp)) 1,
   g.qs.map (fun q => mkSubModCheck q g.H)⟩

def checkOneSubMod (sD jj : Nat) (lo1 hi1 lo5 hi5 : Nat) (sc : SubModCheck) : Bool :=
  let (loB, hiB) := ryBoundsSub sD jj sc.phi
  if Nat.blt hiB (Nat.shiftLeft 1 63) then
    let l1 := fold64 sc.Hq sc.m lo1
    let h1 := fold64 sc.Hq sc.m hi1
    let l5 := fold64 sc.Hq sc.m lo5
    let h5 := fold64 sc.Hq sc.m hi5
    if sc.isComb then
      let lC := Nat.add l1 (rotW 64 sc.Hq sc.mod64 l5 sc.sh5)
      let hC := Nat.add h1 (rotW 64 sc.Hq sc.mod64 h5 sc.sh5)
      simdLe64 sc.h64 (Nat.mul loB sc.copU1) (Nat.land lC sc.copF1) &&
      simdLe64 sc.h64 (Nat.land hC sc.copF1) (Nat.mul hiB sc.copU1)
    else
      simdLe64 sc.h64 (Nat.mul loB sc.copU1) (Nat.land l1 sc.copF1) &&
      simdLe64 sc.h64 (Nat.land h1 sc.copF1) (Nat.mul hiB sc.copU1) &&
      simdLe64 sc.h64 (Nat.mul loB sc.copU5) (Nat.land l5 sc.copF5) &&
      simdLe64 sc.h64 (Nat.land h5 sc.copF5) (Nat.mul hiB sc.copU5)
  else false

def walkSubTree {α : Sort u} (m16 : List (Nat × Nat)) (sg : SubGroupPre) (blk : Nat) :
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → (Nat → Nat → Nat → Nat → Bool → α) → α :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Nat → Nat → Nat → (Nat → Nat → Nat → Nat → Bool → α) → α)
    (fun t p1 p5 lo1 hi1 lo5 hi5 k =>
      if Nat.beq (Nat.add t 1) sg.g.sD then k lo1 hi1 lo5 hi5 true
      else
        let step := Nat.div 65536 sg.g.sD
        let k0 := Nat.add (Nat.mul blk 65536) (Nat.mul t step)
        let a := Nat.add (Nat.mul 6 k0) 1
        let b := Nat.add (Nat.mul 6 (Nat.sub (Nat.add k0 step) 1)) 5
        let sh := Nat.mod k0 sg.g.H
        let c1 := expand13to64 m16 (rotW 13 sg.g.H sg.m13 (Nat.mod p1 sg.m13) sh)
        let c5 := expand13to64 m16 (rotW 13 sg.g.H sg.m13 (Nat.mod p5 sg.m13) sh)
        let llo := ryLogLo a
        let lhi := ryLogHi b
        forceNat (Nat.add lo1 (Nat.mul c1 llo)) fun lo1' =>
        forceNat (Nat.add hi1 (Nat.mul c1 lhi)) fun hi1' =>
        forceNat (Nat.add lo5 (Nat.mul c5 llo)) fun lo5' =>
        forceNat (Nat.add hi5 (Nat.mul c5 lhi)) fun hi5' =>
        let jj := Nat.add (Nat.mul sg.g.sD (Nat.sub blk firstBlock)) (Nat.add t 1)
        let ok := sg.checks.all (checkOneSubMod sg.g.sD jj lo1' hi1' lo5' hi5')
        k lo1' hi1' lo5' hi5' ok)
    (fun d ih t p1 p5 lo1 hi1 lo5 hi5 k =>
      let half := Nat.shiftLeft 1 d
      let step := Nat.div 65536 sg.g.sD
      let halfBits := Nat.mul 13 (Nat.mul half step)
      forceNat (Nat.sub (Nat.shiftLeft 1 halfBits) 1) fun hMask =>
      forceNat (Nat.land p1 hMask) fun p1L =>
      forceNat (Nat.shiftRight p1 halfBits) fun p1R =>
      forceNat (Nat.land p5 hMask) fun p5L =>
      forceNat (Nat.shiftRight p5 halfBits) fun p5R =>
      brk (ih t p1L p5L lo1 hi1 lo5 hi5 fun l1 h1 l5 h5 ok1 =>
        if ok1 then
          brk (ih (Nat.add t half) p1R p5R l1 h1 l5 h5 k)
        else k l1 h1 l5 h5 false))

def checkOneSubGroup (m16 : List (Nat × Nat)) (blk : Nat) (binsLo binsHi : Nat → Nat)
    (p1 p5 : Nat) (sg : SubGroupPre) : Bool :=
  let g := sg.g
  let lo1 := fold64 g.H g.mInit (Nat.land (Nat.shiftRight (binsLo g.bin1) (Nat.mul 64 g.off1)) sg.maskHp)
  let hi1 := fold64 g.H g.mInit (Nat.land (Nat.shiftRight (binsHi g.bin1) (Nat.mul 64 g.off1)) sg.maskHp)
  let lo5 := fold64 g.H g.mInit (Nat.land (Nat.shiftRight (binsLo g.bin5) (Nat.mul 64 g.off5)) sg.maskHp)
  let hi5 := fold64 g.H g.mInit (Nat.land (Nat.shiftRight (binsHi g.bin5) (Nat.mul 64 g.off5)) sg.maskHp)
  walkSubTree m16 sg blk g.dLog 0 p1 p5 lo1 hi1 lo5 hi5 fun _ _ _ _ ok => ok

def checkSubKnots (m16 : List (Nat × Nat)) (sgs : List SubGroupPre)
    (blk : Nat) (s : SuperState) (p1 p5 : Nat) : Bool :=
  withBins8to16 s.lo fun binsLo =>
  withBins8to16 s.hi fun binsHi =>
  sgs.all (checkOneSubGroup m16 blk binsLo binsHi p1 p5)

def walkSuperTree {α : Sort u} (ctx : Expand2754Ctx) (rt : RemTree)
    (kctx : KnotCheckCtx) (m16 : List (Nat × Nat)) (sgs : List SubGroupPre)
    (sp16 : Nat → Nat) (mBit16 : Nat) :
    Nat → Nat → Nat → Nat → SuperState → (SuperState → Bool → α) → α :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → SuperState → (SuperState → Bool → α) → α)
    (fun blk c1 c5 s k =>
      let kStart := Nat.mul blk 65536
      forceNat (Nat.xor mBit16 (Nat.land c1 mBit16)) fun s1 =>
      forceNat (Nat.xor mBit16 (Nat.land c5 mBit16)) fun s5 =>
      forceNat (sp16 s1) fun p1 =>
      forceNat (sp16 s5) fun p5 =>
      let subOk := if Nat.ble firstBlock blk then checkSubKnots m16 sgs blk s p1 p5 else true
      if subOk then
        v4_accumSuperP ctx rt kctx.maskTop5 kStart 65536 p1 p5 s fun s' okAcc =>
          if okAcc then
            let nextBlk := Nat.add blk 1
            if Nat.ble firstBlock nextBlk then
              if checkKnotSuper kctx (Nat.sub nextBlk firstBlock) s' then k s' true else k s' false
            else k s' true
          else k s' false
      else k s false)
    (fun d ih blk c1 c5 s k =>
      let half := Nat.shiftLeft 1 d
      let halfBits := Nat.mul half 65536
      forceNat (Nat.sub (Nat.shiftLeft 1 halfBits) 1) fun hMask =>
      forceNat (Nat.land c1 hMask) fun c1L =>
      forceNat (Nat.shiftRight c1 halfBits) fun c1R =>
      forceNat (Nat.land c5 hMask) fun c5L =>
      forceNat (Nat.shiftRight c5 halfBits) fun c5R =>
      brk (ih blk c1L c5L s fun s1 ok1 =>
        if ok1 then brk (ih (Nat.add blk half) c1R c5R s1 k)
        else k s1 false))

def walkSubBlocks {α : Sort u} (ctx : Expand2754Ctx) (rt : RemTree) (maskTop5 : Nat)
    (spFn : Nat → Nat) (subLen mBitSub : Nat) (skipZero : Bool) :
    Nat → Nat → Nat → Nat → SuperState → (SuperState → Bool → α) → α :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → SuperState → (SuperState → Bool → α) → α)
    (fun kStart c1 c5 s k =>
      if skipZero && Nat.beq kStart 0 then k s true
      else
        forceNat (Nat.xor mBitSub (Nat.land c1 mBitSub)) fun s1 =>
        forceNat (Nat.xor mBitSub (Nat.land c5 mBitSub)) fun s5 =>
        forceNat (spFn s1) fun p1 =>
        forceNat (spFn s5) fun p5 =>
        v4_accumSuperP ctx rt maskTop5 kStart subLen p1 p5 s k)
    (fun d ih kStart c1 c5 s k =>
      let half := Nat.mul (Nat.shiftLeft 1 d) subLen
      forceNat (Nat.sub (Nat.shiftLeft 1 half) 1) fun hMask =>
      forceNat (Nat.land c1 hMask) fun c1L =>
      forceNat (Nat.shiftRight c1 half) fun c1R =>
      forceNat (Nat.land c5 hMask) fun c5L =>
      forceNat (Nat.shiftRight c5 half) fun c5R =>
      brk (ih kStart c1L c5L s fun s1 ok1 =>
        if ok1 then brk (ih (Nat.add kStart half) c1R c5R s1 k)
        else k s1 false))

def runChunk0_32to512 {α : Sort u} (ctx : Expand2754Ctx) (rt : RemTree) (maskTop5 : Nat)
    (sp14 : Nat → Nat) (mBit14 : Nat) (baseBlk : Nat) (nQuad : Nat) (st : SuperState)
    (k : SuperState → Bool → α) : α :=
  Nat.rec (motive := fun _ => Nat → SuperState → (SuperState → Bool → α) → α)
    (fun _ s k' => k' s true)
    (fun _ ih blk s k' =>
      markFour2Branch 2097152 (Nat.mul blk 65536) seeds2160 fun c10 c11 c12 c13 c50 c51 c52 c53 =>
      walkSubBlocks ctx rt maskTop5 sp14 16384 mBit14 false 7 (Nat.mul blk 65536) c10 c50 s fun s1 ok1 =>
      if ok1 then walkSubBlocks ctx rt maskTop5 sp14 16384 mBit14 false 7 (Nat.mul (Nat.add blk 32) 65536) c11 c51 s1 fun s2 ok2 =>
      if ok2 then walkSubBlocks ctx rt maskTop5 sp14 16384 mBit14 false 7 (Nat.mul (Nat.add blk 64) 65536) c12 c52 s2 fun s3 ok3 =>
      if ok3 then walkSubBlocks ctx rt maskTop5 sp14 16384 mBit14 false 7 (Nat.mul (Nat.add blk 96) 65536) c13 c53 s3 fun s4 ok4 =>
      if ok4 then ih (Nat.add blk 128) s4 k' else k' s4 false
      else k' s3 false else k' s2 false else k' s1 false) nQuad baseBlk st k

def checkChunk0Super (dest : SuperState) : Bool :=
  let ctx := mkExpand2754Ctx
  let rt := mkRemTree maxModLeaves
  let kctx := mkKnotCheckCtx
  let m8 := buildMasks 1 13 8 3 8
  let m10 := buildMasks 1 13 10 3 10
  let m12 := buildMasks 1 13 12 3 12
  let m14 := buildMasks 1 13 14 3 14
  forceNat (mask8_13 8) fun mask8 =>
  forceNat (mask8_13 10) fun mask10 =>
  forceNat (mask8_13 12) fun mask12 =>
  forceNat (mask8_13 14) fun mask14 =>
  let sp8 := fun x => Nat.land (Nat.mul (spreadList m8 x) c8_13) mask8
  let sp10 := fun x => Nat.land (Nat.mul (spreadList m10 x) c8_13) mask10
  let sp12 := fun x => Nat.land (Nat.mul (spreadList m12 x) c8_13) mask12
  let sp14 := fun x => Nat.land (Nat.mul (spreadList m14 x) c8_13) mask14
  forceNat (Nat.sub (Nat.shiftLeft 1 256) 1) fun mb8 =>
  forceNat (Nat.sub (Nat.shiftLeft 1 1024) 1) fun mb10 =>
  forceNat (Nat.sub (Nat.shiftLeft 1 4096) 1) fun mb12 =>
  forceNat (Nat.sub (Nat.shiftLeft 1 16384) 1) fun mb14 =>
  forceNat (Nat.sub (Nat.shiftLeft 1 65536) 1) fun mb16 =>
  markOne2Branch 2097152 0 seeds2160 fun c1 c5 =>
  walkSubBlocks ctx rt kctx.maskTop5 sp8 256 mb8 true 8 0 (Nat.land c1 mb16) (Nat.land c5 mb16) ⟨0, 0⟩ fun s1 ok1 =>
  if ok1 then
    walkSubBlocks ctx rt kctx.maskTop5 sp10 1024 mb10 false 6 65536 (Nat.land (Nat.shiftRight c1 65536) mb16) (Nat.land (Nat.shiftRight c5 65536) mb16) s1 fun s2 ok2 =>
    if ok2 then
      walkSubBlocks ctx rt kctx.maskTop5 sp10 1024 mb10 false 7 131072
        (Nat.land (Nat.shiftRight c1 131072) (Nat.sub (Nat.shiftLeft 1 131072) 1))
        (Nat.land (Nat.shiftRight c5 131072) (Nat.sub (Nat.shiftLeft 1 131072) 1)) s2 fun s3 ok3 =>
      if ok3 then
        walkSubBlocks ctx rt kctx.maskTop5 sp12 4096 mb12 false 6 262144
          (Nat.land (Nat.shiftRight c1 262144) (Nat.sub (Nat.shiftLeft 1 262144) 1))
          (Nat.land (Nat.shiftRight c5 262144) (Nat.sub (Nat.shiftLeft 1 262144) 1)) s3 fun s4 ok4 =>
        if ok4 then
          walkSubBlocks ctx rt kctx.maskTop5 sp12 4096 mb12 false 7 524288
            (Nat.land (Nat.shiftRight c1 524288) (Nat.sub (Nat.shiftLeft 1 524288) 1))
            (Nat.land (Nat.shiftRight c5 524288) (Nat.sub (Nat.shiftLeft 1 524288) 1)) s4 fun s5 ok5 =>
          if ok5 then
            walkSubBlocks ctx rt kctx.maskTop5 sp12 4096 mb12 false 8 1048576
              (Nat.shiftRight c1 1048576) (Nat.shiftRight c5 1048576) s5 fun s6 ok6 =>
            if ok6 then
              runChunk0_32to512 ctx rt kctx.maskTop5 sp14 mb14 32 3 s6 fun s7 ok7 =>
              if ok7 then
                markFour2Branch 2097152 (Nat.mul 416 65536) seeds2160 fun d10 d11 d12 _ d50 d51 d52 _ =>
                walkSubBlocks ctx rt kctx.maskTop5 sp14 16384 mb14 false 7 (Nat.mul 416 65536) d10 d50 s7 fun s8 ok8 =>
                if ok8 then
                  walkSubBlocks ctx rt kctx.maskTop5 sp14 16384 mb14 false 7 (Nat.mul 448 65536) d11 d51 s8 fun s9 ok9 =>
                  if ok9 then
                    walkSubBlocks ctx rt kctx.maskTop5 sp14 16384 mb14 false 7 (Nat.mul 480 65536) d12 d52 s9 fun last ok10 =>
                    ok10 && leSuper28 kctx.h64_2754 kctx.maskTop5 last dest
                  else false
                else false
              else false
            else false
          else false
        else false
      else false
    else false
  else false

def runSuper4x2M {α : Sort u} (ctx : Expand2754Ctx) (rt : RemTree)
    (kctx : KnotCheckCtx) (m16 : List (Nat × Nat)) (sgs : List SubGroupPre)
    (sp16 : Nat → Nat) (mBit16 baseBlk : Nat) (st : SuperState)
    (k : SuperState → Bool → α) : α :=
  markFour2Branch 2097152 (Nat.mul baseBlk 65536) seeds2160
    fun c10 c11 c12 c13 c50 c51 c52 c53 =>
    walkSuperTree ctx rt kctx m16 sgs sp16 mBit16 5 baseBlk c10 c50 st fun s1 ok1 =>
    if ok1 then walkSuperTree ctx rt kctx m16 sgs sp16 mBit16 5 (Nat.add baseBlk 32) c11 c51 s1 fun s2 ok2 =>
    if ok2 then walkSuperTree ctx rt kctx m16 sgs sp16 mBit16 5 (Nat.add baseBlk 64) c12 c52 s2 fun s3 ok3 =>
    if ok3 then walkSuperTree ctx rt kctx m16 sgs sp16 mBit16 5 (Nat.add baseBlk 96) c13 c53 s3 k
    else k s3 false else k s2 false else k s1 false

def runSuperMulti {α : Sort u} (ctx : Expand2754Ctx) (rt : RemTree)
    (kctx : KnotCheckCtx) (m16 : List (Nat × Nat)) (sgs : List SubGroupPre)
    (sp16 : Nat → Nat) (mBit16 : Nat) :
    Nat → Nat → SuperState → (SuperState → Bool → α) → α :=
  Nat.rec (motive := fun _ => Nat → SuperState → (SuperState → Bool → α) → α)
    (fun _ s k => k s true)
    (fun _ ih blk s k =>
      runSuper4x2M ctx rt kctx m16 sgs sp16 mBit16 blk s fun s1 ok1 =>
        if ok1 then brk (ih (Nat.add blk 128) s1 k) else k s1 false)

def checkSuper1536 (baseBlk : Nat) (st dest : SuperState) : Bool :=
  let ctx := mkExpand2754Ctx
  let rt := mkRemTree maxModLeaves
  let kctx := mkKnotCheckCtx
  let m16 := masks13to64_16
  let sgs := subGroupDescs.map mkSubGroupPre
  forceNat (Nat.sub (Nat.shiftLeft 1 16384) 1) fun m16k =>
  forceNat (Nat.sub (Nat.shiftLeft 1 4096) 1) fun m4k1 =>
  forceNat (repK 3 1 6144) fun c512 =>
  forceNat (repK 7 (Nat.sub (Nat.shiftLeft 1 512) 1) 6656) fun m512 =>
  forceNat (repK 3 1 768) fun c64 =>
  forceNat (repK 10 (Nat.sub (Nat.shiftLeft 1 64) 1) 832) fun m64m =>
  forceNat (repK 3 1 96) fun c8 =>
  forceNat (repK 13 (Nat.sub (Nat.shiftLeft 1 8) 1) 104) fun m8m =>
  forceNat (mask8_13 16) fun mask16 =>
  let sp16 := spread16_noC4k m16k m4k1 c512 m512 c64 m64m c8 m8m mask16
  forceNat (Nat.sub (Nat.shiftLeft 1 65536) 1) fun mBit16 =>
  runSuperMulti ctx rt kctx m16 sgs sp16 mBit16 12 baseBlk st fun last ok =>
    ok && leSuper28 kctx.h64_2754 kctx.maskTop5 last dest

def checkSuperTail1232 (st dest : SuperState) : Bool :=
  let ctx := mkExpand2754Ctx
  let rt := mkRemTree maxModLeaves
  let kctx := mkKnotCheckCtx
  let m16 := masks13to64_16
  let sgs := subGroupDescs.map mkSubGroupPre
  forceNat (Nat.sub (Nat.shiftLeft 1 16384) 1) fun m16k =>
  forceNat (Nat.sub (Nat.shiftLeft 1 4096) 1) fun m4k1 =>
  forceNat (repK 3 1 6144) fun c512 =>
  forceNat (repK 7 (Nat.sub (Nat.shiftLeft 1 512) 1) 6656) fun m512 =>
  forceNat (repK 3 1 768) fun c64 =>
  forceNat (repK 10 (Nat.sub (Nat.shiftLeft 1 64) 1) 832) fun m64m =>
  forceNat (repK 3 1 96) fun c8 =>
  forceNat (repK 13 (Nat.sub (Nat.shiftLeft 1 8) 1) 104) fun m8m =>
  forceNat (mask8_13 16) fun mask16 =>
  let sp16 := spread16_noC4k m16k m4k1 c512 m512 c64 m64m c8 m8m mask16
  forceNat (Nat.sub (Nat.shiftLeft 1 65536) 1) fun mBit16 =>
  runSuperMulti ctx rt kctx m16 sgs sp16 mBit16 9 22016 st fun s1 ok1 =>
  if ok1 then
    markOne2Branch 4194304 (Nat.mul 23168 65536) seeds2160 fun c10 c50 =>
    walkSuperTree ctx rt kctx m16 sgs sp16 mBit16 6 23168 c10 c50 s1 fun s2 ok2 =>
    if ok2 then
      markOne2Branch 1048576 (Nat.mul 23232 65536) seeds2160 fun c11 c51 =>
      walkSuperTree ctx rt kctx m16 sgs sp16 mBit16 4 23232 c11 c51 s2 fun last ok3 =>
        ok3 && leSuper28 kctx.h64_2754 kctx.maskTop5 last dest
    else false
  else false

def checkChunk0_0to32 (dest : SuperState) : Bool :=
  let ctx := mkExpand2754Ctx
  let rt := mkRemTree maxModLeaves
  let kctx := mkKnotCheckCtx
  forceNat (Nat.sub (Nat.shiftLeft 1 256) 1) fun mb8 =>
  forceNat (Nat.sub (Nat.shiftLeft 1 1024) 1) fun mb10 =>
  forceNat (Nat.sub (Nat.shiftLeft 1 4096) 1) fun mb12 =>
  forceNat (Nat.sub (Nat.shiftLeft 1 65536) 1) fun mb16 =>
  forceNat (Nat.sub (Nat.shiftLeft 1 131072) 1) fun mb17 =>
  forceNat (Nat.sub (Nat.shiftLeft 1 262144) 1) fun mb18 =>
  forceNat (Nat.sub (Nat.shiftLeft 1 524288) 1) fun mb19 =>
  let sp8 (x : Nat) := Nat.land (Nat.mul (spreadList (buildMasks 1 13 8 3 8) x) c8_13) (mask8_13 8)
  let sp10 (x : Nat) := Nat.land (Nat.mul (spreadList (buildMasks 1 13 10 3 10) x) c8_13) (mask8_13 10)
  let sp12 (x : Nat) := Nat.land (Nat.mul (spreadList (buildMasks 1 13 12 3 12) x) c8_13) (mask8_13 12)
  markOne2Branch 2097152 0 seeds2160 fun c1 c5 =>
  walkSubBlocks ctx rt kctx.maskTop5 sp8 256 mb8 true 8 0 (Nat.land c1 mb16) (Nat.land c5 mb16) ⟨0, 0⟩ fun s1 ok1 =>
  if ok1 then
    walkSubBlocks ctx rt kctx.maskTop5 sp10 1024 mb10 false 6 65536
      (Nat.land (Nat.shiftRight c1 65536) mb16) (Nat.land (Nat.shiftRight c5 65536) mb16) s1 fun s2 ok2 =>
    if ok2 then
      walkSubBlocks ctx rt kctx.maskTop5 sp10 1024 mb10 false 7 131072
        (Nat.land (Nat.shiftRight c1 131072) mb17) (Nat.land (Nat.shiftRight c5 131072) mb17) s2 fun s3 ok3 =>
      if ok3 then
        walkSubBlocks ctx rt kctx.maskTop5 sp12 4096 mb12 false 6 262144
          (Nat.land (Nat.shiftRight c1 262144) mb18) (Nat.land (Nat.shiftRight c5 262144) mb18) s3 fun s4 ok4 =>
        if ok4 then
          walkSubBlocks ctx rt kctx.maskTop5 sp12 4096 mb12 false 7 524288
            (Nat.land (Nat.shiftRight c1 524288) mb19) (Nat.land (Nat.shiftRight c5 524288) mb19) s4 fun s5 ok5 =>
          if ok5 then
            walkSubBlocks ctx rt kctx.maskTop5 sp12 4096 mb12 false 8 1048576
              (Nat.shiftRight c1 1048576) (Nat.shiftRight c5 1048576) s5 fun last ok6 =>
              ok6 && leSuper28 kctx.h64_2754 kctx.maskTop5 last dest
          else false
        else false
      else false
    else false
  else false

def checkChunk0_128 (baseBlk : Nat) (st dest : SuperState) : Bool :=
  let ctx := mkExpand2754Ctx
  let rt := mkRemTree maxModLeaves
  let kctx := mkKnotCheckCtx
  forceNat (Nat.sub (Nat.shiftLeft 1 16384) 1) fun mb14 =>
  let sp14 (x : Nat) := Nat.land (Nat.mul (spreadList (buildMasks 1 13 14 3 14) x) c8_13) (mask8_13 14)
  runChunk0_32to512 ctx rt kctx.maskTop5 sp14 mb14 baseBlk 1 st fun last ok =>
    ok && leSuper28 kctx.h64_2754 kctx.maskTop5 last dest

def checkChunk0_416to512 (st dest : SuperState) : Bool :=
  let ctx := mkExpand2754Ctx
  let rt := mkRemTree maxModLeaves
  let kctx := mkKnotCheckCtx
  forceNat (Nat.sub (Nat.shiftLeft 1 16384) 1) fun mb14 =>
  let sp14 (x : Nat) := Nat.land (Nat.mul (spreadList (buildMasks 1 13 14 3 14) x) c8_13) (mask8_13 14)
  markFour2Branch 2097152 (Nat.mul 416 65536) seeds2160 fun d10 d11 d12 _ d50 d51 d52 _ =>
  walkSubBlocks ctx rt kctx.maskTop5 sp14 16384 mb14 false 7 (Nat.mul 416 65536) d10 d50 st fun s8 ok8 =>
  if ok8 then
    walkSubBlocks ctx rt kctx.maskTop5 sp14 16384 mb14 false 7 (Nat.mul 448 65536) d11 d51 s8 fun s9 ok9 =>
    if ok9 then
      walkSubBlocks ctx rt kctx.maskTop5 sp14 16384 mb14 false 7 (Nat.mul 480 65536) d12 d52 s9 fun last ok10 =>
      ok10 && leSuper28 kctx.h64_2754 kctx.maskTop5 last dest
    else false
  else false

def checkSuperN (n baseBlk : Nat) (st dest : SuperState) : Bool :=
  let ctx := mkExpand2754Ctx
  let rt := mkRemTree maxModLeaves
  let kctx := mkKnotCheckCtx
  let m16 := masks13to64_16
  let sgs := subGroupDescs.map mkSubGroupPre
  forceNat (Nat.sub (Nat.shiftLeft 1 16384) 1) fun m16k =>
  forceNat (Nat.sub (Nat.shiftLeft 1 4096) 1) fun m4k1 =>
  forceNat (repK 3 1 6144) fun c512 =>
  forceNat (repK 7 (Nat.sub (Nat.shiftLeft 1 512) 1) 6656) fun m512 =>
  forceNat (repK 3 1 768) fun c64 =>
  forceNat (repK 10 (Nat.sub (Nat.shiftLeft 1 64) 1) 832) fun m64m =>
  forceNat (repK 3 1 96) fun c8 =>
  forceNat (repK 13 (Nat.sub (Nat.shiftLeft 1 8) 1) 104) fun m8m =>
  forceNat (mask8_13 16) fun mask16 =>
  let sp16 := spread16_noC4k m16k m4k1 c512 m512 c64 m64m c8 m8m mask16
  forceNat (Nat.sub (Nat.shiftLeft 1 65536) 1) fun mBit16 =>
  runSuperMulti ctx rt kctx m16 sgs sp16 mBit16 n baseBlk st fun last ok =>
    ok && leSuper28 kctx.h64_2754 kctx.maskTop5 last dest

def checkSuperTail80 (st dest : SuperState) : Bool :=
  let ctx := mkExpand2754Ctx
  let rt := mkRemTree maxModLeaves
  let kctx := mkKnotCheckCtx
  let m16 := masks13to64_16
  let sgs := subGroupDescs.map mkSubGroupPre
  forceNat (Nat.sub (Nat.shiftLeft 1 16384) 1) fun m16k =>
  forceNat (Nat.sub (Nat.shiftLeft 1 4096) 1) fun m4k1 =>
  forceNat (repK 3 1 6144) fun c512 =>
  forceNat (repK 7 (Nat.sub (Nat.shiftLeft 1 512) 1) 6656) fun m512 =>
  forceNat (repK 3 1 768) fun c64 =>
  forceNat (repK 10 (Nat.sub (Nat.shiftLeft 1 64) 1) 832) fun m64m =>
  forceNat (repK 3 1 96) fun c8 =>
  forceNat (repK 13 (Nat.sub (Nat.shiftLeft 1 8) 1) 104) fun m8m =>
  forceNat (mask8_13 16) fun mask16 =>
  let sp16 := spread16_noC4k m16k m4k1 c512 m512 c64 m64m c8 m8m mask16
  forceNat (Nat.sub (Nat.shiftLeft 1 65536) 1) fun mBit16 =>
  markOne2Branch 4194304 (Nat.mul 23168 65536) seeds2160 fun c10 c50 =>
  walkSuperTree ctx rt kctx m16 sgs sp16 mBit16 6 23168 c10 c50 st fun s2 ok2 =>
  if ok2 then
    markOne2Branch 1048576 (Nat.mul 23232 65536) seeds2160 fun c11 c51 =>
    walkSuperTree ctx rt kctx m16 sgs sp16 mBit16 4 23232 c11 c51 s2 fun last ok3 =>
      ok3 && leSuper28 kctx.h64_2754 kctx.maskTop5 last dest
  else false


def minFast (a b : Nat) : Nat := Bool.rec b a (Nat.ble a b)
def maxFast (a b : Nat) : Nat := Bool.rec a b (Nat.ble a b)

def bud2PF (b0 s1 b1 s2 j : Nat) : Nat :=
  forceNat (Nat.add b0 (Nat.mul s1 j)) fun v1 =>
  forceNat (Nat.add b1 (Nat.mul s2 j)) fun v2 =>
  Bool.rec v2 v1 (Nat.ble v1 v2)

def budR64Params (tbl64 phi : Nat) : Nat × Nat × Nat × Nat × Nat :=
  let w := Nat.shiftRight tbl64 (Nat.shiftLeft phi 6)
  (Nat.land w 65535,
   Nat.land (Nat.shiftRight w 16) 255,
   Nat.land (Nat.shiftRight w 24) 65535,
   Nat.land (Nat.shiftRight w 40) 255,
   Nat.land (Nat.shiftRight w 48) 65535)

def budR64For (tbl64 phi j : Nat) : Nat :=
  let p := budR64Params tbl64 phi
  bud2PF p.1 p.2.1 p.2.2.1 p.2.2.2.1 (Nat.sub j p.2.2.2.2)

def mSegOfF (j : Nat) : Nat :=
  let q := Nat.shiftRight j 9
  Bool.rec 35 q (Nat.ble q 35)

def mSegC0F (s : Nat) : Nat :=
  Nat.land (Nat.shiftRight mSegC0Tbl (Nat.mul 48 s)) 0xffffffffffff

def mSegC1F (s : Nat) : Nat :=
  Nat.land (Nat.shiftRight mSegC1Tbl (Nat.shiftLeft s 5)) 0xffffffff

def mSegC2F (s : Nat) : Nat :=
  Nat.land (Nat.shiftRight mSegC2Tbl (Nat.shiftLeft s 4)) 0xffff

def mNumF (j : Nat) : Nat :=
  let s := mSegOfF j
  let u := Nat.sub j (Nat.shiftLeft s 9)
  Nat.add (Nat.add (mSegC0F s) (Nat.mul (mSegC1F s) u)) (Nat.mul (Nat.mul (mSegC2F s) u) u)

def mNumSubF (sD jj : Nat) : Nat :=
  let s := mSegOfF (Nat.div jj sD)
  let u := Nat.sub jj (Nat.mul sD (Nat.shiftLeft s 9))
  Nat.add
    (Nat.add (Nat.mul (Nat.mul sD sD) (mSegC0F s)) (Nat.mul (Nat.mul sD (mSegC1F s)) u))
    (Nat.mul (Nat.mul (mSegC2F s) u) u)

def ryBounds64 (tbl64 sD jj phi : Nat) : Nat × Nat :=
  let bud := budR64For tbl64 phi (Nat.div jj sD)
  let mDS := Nat.mul (Nat.mul sD sD) mDen
  let den := Nat.mul phi mDS
  let num := Nat.add (Nat.mul (knotSub sD jj) mDS) (mNumSubF sD jj)
  let cLo := Nat.div (Nat.shiftLeft num 28) den
  let bSc := Nat.shiftLeft bud 28
  (Nat.sub (Nat.add cLo 1) bSc, Nat.add cLo bSc)

def ryBounds64F (tbl64 sD jj phi : Nat) (k : Nat → Nat → Bool) : Bool :=
  let bud := budR64For tbl64 phi (Nat.div jj sD)
  let mDS := Nat.mul (Nat.mul sD sD) mDen
  let den := Nat.mul phi mDS
  let num := Nat.add (Nat.mul (knotSub sD jj) mDS) (mNumSubF sD jj)
  forceNat (Nat.div (Nat.shiftLeft num 28) den) fun cLo =>
  let bSc := Nat.shiftLeft bud 28
  forceNat (Nat.sub (Nat.add cLo 1) bSc) fun loB =>
  forceNat (Nat.add cLo bSc) fun hiB =>
  k loB hiB

def withSeedsPat {α : Sort u} (L : Nat) :
    List (Nat × Nat × Nat) → (List (Nat × Nat × Nat × Nat) → α) → α
  | [], k => k []
  | e :: es, k =>
    let p := e.1
    forceNat (pat2K (Nat.add L p) p) fun st =>
    withSeedsPat L es fun rest =>
      k ((p, Nat.sub p e.2.1, Nat.sub p e.2.2, st) :: rest)

def markFourPatGo {α : Sort u} (b0 b1 b2 b3 : Nat)
    (k : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → α) :
    List (Nat × Nat × Nat × Nat) → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → α :=
  List.rec (motive := fun _ => Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → α)
    (fun c10 c11 c12 c13 c50 c51 c52 c53 => k c10 c11 c12 c13 c50 c51 c52 c53)
    (fun e _ ih c10 c11 c12 c13 c50 c51 c52 c53 =>
      let p := e.1
      let po1 := e.2.1
      let po5 := e.2.2.1
      let st := e.2.2.2
      let r0 := Nat.mod b0 p
      let r1 := Nat.mod b1 p
      let r2 := Nat.mod b2 p
      let r3 := Nat.mod b3 p
      forceNat (Nat.lor c10 (Nat.shiftRight st (Nat.mod (Nat.add r0 po1) p))) fun c10' =>
      forceNat (Nat.lor c11 (Nat.shiftRight st (Nat.mod (Nat.add r1 po1) p))) fun c11' =>
      forceNat (Nat.lor c12 (Nat.shiftRight st (Nat.mod (Nat.add r2 po1) p))) fun c12' =>
      forceNat (Nat.lor c13 (Nat.shiftRight st (Nat.mod (Nat.add r3 po1) p))) fun c13' =>
      forceNat (Nat.lor c50 (Nat.shiftRight st (Nat.mod (Nat.add r0 po5) p))) fun c50' =>
      forceNat (Nat.lor c51 (Nat.shiftRight st (Nat.mod (Nat.add r1 po5) p))) fun c51' =>
      forceNat (Nat.lor c52 (Nat.shiftRight st (Nat.mod (Nat.add r2 po5) p))) fun c52' =>
      forceNat (Nat.lor c53 (Nat.shiftRight st (Nat.mod (Nat.add r3 po5) p))) fun c53' =>
      brk (ih c10' c11' c12' c13' c50' c51' c52' c53'))

def markFourPat2Branch {α : Sort u} (L b0 : Nat) (pats : List (Nat × Nat × Nat × Nat))
    (k : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → α) : α :=
  let b1 := Nat.add b0 L
  let b2 := Nat.add b1 L
  let b3 := Nat.add b2 L
  markFourPatGo b0 b1 b2 b3 k pats 0 0 0 0 0 0 0 0

def evalRemTreeBU (kStart : Nat) : RemTree → Nat → Nat → Nat
  | .leaf lf m, x1, x5 =>
    let sh := Nat.mod kStart lf.H
    forceNat (Nat.mod x1 m) fun u1 =>
    forceNat (Nat.mod x5 m) fun u5 =>
    Bool.rec
      (forceNat (rotW 13 lf.H m u1 sh) fun vr1 =>
       forceNat (rotW 13 lf.H m u5 sh) fun vr5 =>
       Nat.add
         (Nat.shiftLeft vr1 (Nat.add (Nat.mul 10368 lf.bin1) (Nat.mul 13 lf.off1)))
         (Nat.shiftLeft vr5 (Nat.add (Nat.mul 10368 lf.bin5) (Nat.mul 13 lf.off5))))
      (forceNat (Nat.add u1 (rotW 13 lf.H m u5 lf.sh5)) fun vc =>
       forceNat (rotW 13 lf.H m vc sh) fun vr =>
       Nat.shiftLeft vr (Nat.add (Nat.mul 10368 lf.bin1) (Nat.mul 13 lf.off1)))
      lf.isComb
  | .node m l r, x1, x5 =>
    forceNat (Nat.mod x1 m) fun y1 =>
    forceNat (Nat.mod x5 m) fun y5 =>
    forceNat (evalRemTreeBU kStart l y1 y5) fun vl =>
    forceNat (evalRemTreeBU kStart r y1 y5) fun vr =>
    Nat.add vl vr

def v4_accumSuperPF {α : Sort u} (ctx : Expand2754Ctx) (rt : RemTree) (maskTop5 : Nat)
    (kStart len p1 p5 : Nat) (st : SuperState) (k : SuperState → Bool → α) : α :=
  let a := maxFast (Nat.mul 6 kStart) 2161
  let b := Nat.add (Nat.mul 6 (Nat.sub (Nat.add kStart len) 1)) 5
  forceNat (ryLogLo a) fun llo =>
  forceNat (ryLogHi b) fun lhi =>
  forceNat (evalRemTreeBU kStart rt p1 p5) fun vAll =>
  forceNat (v4_expandSuper2754 ctx vAll) fun cAll =>
  forceNat (Nat.add st.lo (Nat.mul cAll llo)) fun lo' =>
  forceNat (Nat.add st.hi (Nat.mul cAll lhi)) fun hi' =>
  let ok := Nat.beq (Nat.land lo' maskTop5) 0 && Nat.beq (Nat.land hi' maskTop5) 0
  k ⟨lo', hi'⟩ ok

def findLow64 : Nat → Nat → Nat → Nat × Nat
  | 0, sh, v => (sh, v)
  | f + 1, sh, v =>
    Bool.rec (sh, v) (findLow64 f (Nat.add sh 64) (Nat.shiftRight v 64))
      (Nat.beq (Nat.land v 0xffffffffffffffff) 0)

def compactMaskOf (uMask : Nat) : Nat × Nat :=
  Bool.rec (findLow64 2800 0 uMask) (0, 0) (Nat.beq uMask 0)

structure PhiCompactMask where
  phi : Nat
  sh : Nat
  cMask : Nat

structure KnotZoneCtx where
  h64_2754 : Nat
  maskTop5 : Nat
  copFullAll : Nat
  phiCompact : List PhiCompactMask
  nmAll : List NonMaxPre
  nmSmall : List NonMaxPre

def mkKnotZoneCtx : KnotZoneCtx :=
  let h64 := repNBits 12 2754 (Nat.shiftLeft 1 63) 64
  let m5 := repNBits 12 2754 (Nat.mul 31 (Nat.shiftLeft 1 59)) 64
  let full := sliceList.foldl (fun acc sl => Nat.add acc (sliceCopFullAt sl)) 0
  let pCompact := maxPhis.map fun phi =>
    let uMask := (sliceList.filter (fun sl => Nat.beq sl.phi phi)).foldl
      (fun acc sl => Nat.add acc (sliceCopUnitAt sl)) 0
    let sc := compactMaskOf uMask
    PhiCompactMask.mk phi sc.1 sc.2
  let nmAll := nonMaxList.map mkNonMaxPre
  let nmSmall := (nonMaxList.filter (fun nm => Nat.blt nm.phi 10)).map mkNonMaxPre
  ⟨h64, m5, full, pCompact, nmAll, nmSmall⟩

def evalPhiCompactStep64 (tbl64 j num1 : Nat) (acc : Nat × Nat × Bool) (e : PhiCompactMask) : Nat × Nat × Bool :=
  let bud := budR64For tbl64 e.phi j
  forceNat (Nat.div num1 (Nat.mul e.phi mDen)) fun cLo =>
  let bSc := Nat.shiftLeft bud 28
  forceNat (Nat.sub (Nat.add cLo 1) bSc) fun loB =>
  forceNat (Nat.add cLo bSc) fun hiB =>
  forceNat (Nat.add acc.1 (Nat.shiftLeft (Nat.mul loB e.cMask) e.sh)) fun lv =>
  forceNat (Nat.add acc.2.1 (Nat.shiftLeft (Nat.mul hiB e.cMask) e.sh)) fun hv =>
  (lv, hv, acc.2.2 && Nat.blt hiB (Nat.shiftLeft 1 63))

def sliceSlotBound64F (tbl64 j num1 : Nat) (s : SuperState) (ctx : KnotZoneCtx) : Bool :=
  let res := ctx.phiCompact.foldl (evalPhiCompactStep64 tbl64 j num1) (0, 0, true)
  res.2.2 &&
    simdLe64 ctx.h64_2754 res.1 (Nat.land s.lo ctx.copFullAll) &&
    simdLe64 ctx.h64_2754 (Nat.land s.hi ctx.copFullAll) res.2.1

def checkOneNonMax64F (tbl64 j num1 : Nat) (binsLo binsHi : Nat → Nat) (p : NonMaxPre) : Bool :=
  let nm := p.nm
  let bud := budR64For tbl64 nm.phi j
  forceNat (Nat.div num1 (Nat.mul nm.phi mDen)) fun cLo =>
  let bSc := Nat.shiftLeft bud 28
  forceNat (Nat.sub (Nat.add cLo 1) bSc) fun loB =>
  forceNat (Nat.add cLo bSc) fun hiB =>
  Bool.rec
    false
    (let sh1 := Nat.mul 64 nm.off1
     forceNat (fold64 nm.Hq nm.m (Nat.land (Nat.shiftRight (binsLo nm.bin1) sh1) p.maskHp)) fun lo1 =>
     forceNat (fold64 nm.Hq nm.m (Nat.land (Nat.shiftRight (binsHi nm.bin1) sh1) p.maskHp)) fun hi1 =>
     Bool.rec
       (let sh5 := Nat.mul 64 nm.off5
        forceNat (fold64 nm.Hq nm.m (Nat.land (Nat.shiftRight (binsLo nm.bin5) sh5) p.maskHp)) fun lo5 =>
        forceNat (fold64 nm.Hq nm.m (Nat.land (Nat.shiftRight (binsHi nm.bin5) sh5) p.maskHp)) fun hi5 =>
        Bool.rec
          (simdLe64 p.h64 (Nat.mul loB p.copU1) (Nat.land lo1 p.copF1) &&
           simdLe64 p.h64 (Nat.land hi1 p.copF1) (Nat.mul hiB p.copU1) &&
           simdLe64 p.h64 (Nat.mul loB p.copU5) (Nat.land lo5 p.copF5) &&
           simdLe64 p.h64 (Nat.land hi5 p.copF5) (Nat.mul hiB p.copU5))
          (forceNat (Nat.add lo1 (rotW 64 nm.Hq p.mod64 lo5 nm.sh5)) fun loC =>
           forceNat (Nat.add hi1 (rotW 64 nm.Hq p.mod64 hi5 nm.sh5)) fun hiC =>
           simdLe64 p.h64 (Nat.mul loB p.copU1) (Nat.land loC p.copF1) &&
           simdLe64 p.h64 (Nat.land hiC p.copF1) (Nat.mul hiB p.copU1))
          nm.isComb)
       (simdLe64 p.h64 (Nat.mul loB p.copU1) (Nat.land lo1 p.copF1) &&
        simdLe64 p.h64 (Nat.land hi1 p.copF1) (Nat.mul hiB p.copU1))
       nm.pComb)
    (Nat.blt hiB (Nat.shiftLeft 1 63))

def withBinsSmall9_15_16 {α : Sort u} (vec : Nat) (k : (Nat → Nat) → α) : α :=
  let m1 := Nat.sub (Nat.shiftLeft 1 10368) 1
  forceNat (Nat.land (Nat.shiftRight vec 93312) m1) fun b9 =>
  forceNat (Nat.shiftRight vec 155520) fun b1516 =>
  forceNat (Nat.land b1516 m1) fun b15 =>
  forceNat (Nat.shiftRight b1516 10368) fun b16 =>
  k (fun b => Bool.rec (Bool.rec b16 b15 (Nat.beq b 15)) b9 (Nat.beq b 9))

def checkKnot64F (tbl64 jBaseSup kSupBig : Nat) (ctx : KnotZoneCtx) (j : Nat) (s : SuperState) : Bool :=
  forceNat (Nat.shiftLeft (Nat.add (Nat.mul (knot j) mDen) (mNumF j)) 28) fun num1 =>
  Bool.rec
    (withBinsSmall9_15_16 s.lo fun binsLo =>
     withBinsSmall9_15_16 s.hi fun binsHi =>
     ctx.nmSmall.all (checkOneNonMax64F tbl64 j num1 binsLo binsHi))
    (Bool.rec
      false
      (withBins8to16 s.lo fun binsLo =>
       withBins8to16 s.hi fun binsHi =>
       ctx.nmAll.all (checkOneNonMax64F tbl64 j num1 binsLo binsHi))
      (sliceSlotBound64F tbl64 j num1 s ctx))
    (Nat.beq (Nat.mod (Nat.sub j jBaseSup) kSupBig) 0)

def checkOneSubMod64F (tbl64 sD jj : Nat) (lo1 hi1 lo5 hi5 : Nat) (sc : SubModCheck) : Bool :=
  ryBounds64F tbl64 sD jj sc.phi fun loB hiB =>
  Bool.rec
    false
    (forceNat (fold64 sc.Hq sc.m lo1) fun l1 =>
     forceNat (fold64 sc.Hq sc.m hi1) fun h1 =>
     forceNat (fold64 sc.Hq sc.m lo5) fun l5 =>
     forceNat (fold64 sc.Hq sc.m hi5) fun h5 =>
     Bool.rec
       (simdLe64 sc.h64 (Nat.mul loB sc.copU1) (Nat.land l1 sc.copF1) &&
        simdLe64 sc.h64 (Nat.land h1 sc.copF1) (Nat.mul hiB sc.copU1) &&
        simdLe64 sc.h64 (Nat.mul loB sc.copU5) (Nat.land l5 sc.copF5) &&
        simdLe64 sc.h64 (Nat.land h5 sc.copF5) (Nat.mul hiB sc.copU5))
       (forceNat (Nat.add l1 (rotW 64 sc.Hq sc.mod64 l5 sc.sh5)) fun lC =>
        forceNat (Nat.add h1 (rotW 64 sc.Hq sc.mod64 h5 sc.sh5)) fun hC =>
        simdLe64 sc.h64 (Nat.mul loB sc.copU1) (Nat.land lC sc.copF1) &&
        simdLe64 sc.h64 (Nat.land hC sc.copF1) (Nat.mul hiB sc.copU1))
       sc.isComb)
    (Nat.blt hiB (Nat.shiftLeft 1 63))

def walkSubDirect64 {α : Sort u} (tbl64 : Nat) (m16 : List (Nat × Nat)) (sg : SubGroupPre) (blk : Nat) :
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → (Nat → Nat → Nat → Nat → Bool → α) → α :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Nat → Nat → Nat → (Nat → Nat → Nat → Nat → Bool → α) → α)
    (fun t p1 p5 lo1 hi1 lo5 hi5 k =>
      Bool.rec
        (let step := Nat.div 65536 sg.g.sD
         let k0 := Nat.add (Nat.mul blk 65536) (Nat.mul t step)
         let a := Nat.add (Nat.mul 6 k0) 1
         let b := Nat.add (Nat.mul 6 (Nat.sub (Nat.add k0 step) 1)) 5
         let sh := Nat.mod k0 sg.g.H
         forceNat (expand13to64 m16 (rotW 13 sg.g.H sg.m13 (Nat.mod p1 sg.m13) sh)) fun c1 =>
         forceNat (expand13to64 m16 (rotW 13 sg.g.H sg.m13 (Nat.mod p5 sg.m13) sh)) fun c5 =>
         forceNat (ryLogLo a) fun llo =>
         forceNat (ryLogHi b) fun lhi =>
         forceNat (Nat.add lo1 (Nat.mul c1 llo)) fun lo1' =>
         forceNat (Nat.add hi1 (Nat.mul c1 lhi)) fun hi1' =>
         forceNat (Nat.add lo5 (Nat.mul c5 llo)) fun lo5' =>
         forceNat (Nat.add hi5 (Nat.mul c5 lhi)) fun hi5' =>
         let jj := Nat.add (Nat.mul sg.g.sD (Nat.sub blk firstBlock)) (Nat.add t 1)
         let ok := sg.checks.all (checkOneSubMod64F tbl64 sg.g.sD jj lo1' hi1' lo5' hi5')
         k lo1' hi1' lo5' hi5' ok)
        (k lo1 hi1 lo5 hi5 true)
        (Nat.beq (Nat.add t 1) sg.g.sD))
    (fun d ih t p1 p5 lo1 hi1 lo5 hi5 k =>
      let half := Nat.shiftLeft 1 d
      let step := Nat.div 65536 sg.g.sD
      let halfBits := Nat.mul 13 (Nat.mul half step)
      forceNat (Nat.sub (Nat.shiftLeft 1 halfBits) 1) fun hMask =>
      forceNat (Nat.land p1 hMask) fun p1L =>
      forceNat (Nat.shiftRight p1 halfBits) fun p1R =>
      forceNat (Nat.land p5 hMask) fun p5L =>
      forceNat (Nat.shiftRight p5 halfBits) fun p5R =>
      brk (ih t p1L p5L lo1 hi1 lo5 hi5 fun l1 h1 l5 h5 ok1 =>
        Bool.rec (k l1 h1 l5 h5 false) (brk (ih (Nat.add t half) p1R p5R l1 h1 l5 h5 k)) ok1))

def checkSubKnots64F (tbl64 : Nat) (bin16Only : Bool)
    (m16 : List (Nat × Nat)) (sgs : List SubGroupPre)
    (blk : Nat) (s : SuperState) (p1 p5 : Nat) : Bool :=
  let runWithBins (binsLo binsHi : Nat → Nat) : Bool :=
    sgs.all fun sg =>
      let g := sg.g
      forceNat (fold64 g.H g.mInit (Nat.land (Nat.shiftRight (binsLo g.bin1) (Nat.mul 64 g.off1)) sg.maskHp)) fun lo1 =>
      forceNat (fold64 g.H g.mInit (Nat.land (Nat.shiftRight (binsHi g.bin1) (Nat.mul 64 g.off1)) sg.maskHp)) fun hi1 =>
      forceNat (fold64 g.H g.mInit (Nat.land (Nat.shiftRight (binsLo g.bin5) (Nat.mul 64 g.off5)) sg.maskHp)) fun lo5 =>
      forceNat (fold64 g.H g.mInit (Nat.land (Nat.shiftRight (binsHi g.bin5) (Nat.mul 64 g.off5)) sg.maskHp)) fun hi5 =>
      walkSubDirect64 tbl64 m16 sg blk g.dLog 0 p1 p5 lo1 hi1 lo5 hi5 fun _ _ _ _ ok => ok
  Bool.rec
    (withBins8to16 s.lo fun binsLo =>
     withBins8to16 s.hi fun binsHi =>
     runWithBins binsLo binsHi)
    (forceNat (Nat.shiftRight s.lo 165888) fun b16Lo =>
     forceNat (Nat.shiftRight s.hi 165888) fun b16Hi =>
     runWithBins (fun _ => b16Lo) (fun _ => b16Hi))
    bin16Only

structure RYZoneCfg where
  tbl64 : Nat
  jBaseSup : Nat
  kSupBig : Nat
  bin16Only : Bool
  sgsDesc : List SubGroupDesc

def ryZoneCfg_0_tbl : Nat := 0x23599082bc8000000000000000000000035a0012c300000000000000000000000000000000000000000000000000000003e7f0328d4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000231f6032e1900000000000000000000000000000000000000000000000000000000000000000000000000000000000000373801307f0000000000000000000000000000000000000000000000000000013274022c18000000000000000000000000000000000000000000000000000000000000000000000000000000000000003d3c023674000000000000000000000132af032ef20000000000000000000000000000000000000000000000000000003eb50234c500000000000000000000003e8c032f40000000000000000000000000000000000000000000000000000000447202373200000000000000000000023644063084000000000000000000000134ed0e2b2200000000000000000000003fcf022f9d0000000000000000000001364a082d6d00000000000000000000000000000000000000000000000000000248950e37bb00000000000000000000004e00084a0d000000000000000000000043b10332240000000000000000000000449303344c00000000000000000000013a8202391e00000000000000000000000000000000000000000000000000000057e00436ec0000000000000000000000000000000000000000000000000000024030033ad40000000000000000000000589a04361900000000000000000000013f970237dc0000000000000000000000000000000000000000000000000000023f500a39980000000000000000000001399c02360b00000000000000000000023e0b08316500000000000000000000024c2a083ad400000000000000000000005631024b2000000000000000000000000000000000000000000000000000000052ac1438bb00000000000000000000013a1f03364000000000000000000000014fae0549850000000000000000000000577a0c3abd00000000000000000000006e7520564200000000000000000000058bb9186bf600000000000000000000000000000000
def ryZoneCfg_0_sgs : List SubGroupDesc := [⟨4, 16, 2, 60, 10, 5, 16, 78, 16, 88, [3, 4]⟩, ⟨3, 8, 4, 72, 12, 3, 16, 54, 16, 66, [8]⟩, ⟨2, 4, 12, 72, 12, 1, 16, 54, 16, 66, [9]⟩, ⟨1, 2, 12, 72, 12, 1, 16, 54, 16, 66, [24]⟩, ⟨2, 4, 10, 60, 10, 1, 16, 78, 16, 88, [5, 12]⟩, ⟨1, 2, 10, 60, 10, 1, 16, 78, 16, 88, [15, 20]⟩, ⟨2, 4, 14, 84, 14, 1, 16, 0, 16, 14, [7]⟩, ⟨1, 2, 16, 96, 16, 1, 9, 146, 15, 114, [16]⟩]
def ryZoneCfg_0 : RYZoneCfg := ⟨ryZoneCfg_0_tbl, 0, 1, false, ryZoneCfg_0_sgs⟩

def ryZoneCfg_1_tbl : Nat := 0x23599082bc8000000000000000000000035a0012c300000000000000000000000000000000000000000000000000000003e7f0328d4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000231f6032e1900000000000000000000000000000000000000000000000000000000000000000000000000000000000000373801307f0000000000000000000000000000000000000000000000000000013274022c18000000000000000000000000000000000000000000000000000000000000000000000000000000000000003d3c023674000000000000000000000132af032ef20000000000000000000000000000000000000000000000000000003eb50234c500000000000000000000003e8c032f40000000000000000000000000000000000000000000000000000000447202373200000000000000000000023644063084000000000000000000000134ed0e2b2200000000000000000000003fcf022f9d0000000000000000000001364a082d6d00000000000000000000000000000000000000000000000000000248950e37bb00000000000000000000004e00084a0d000000000000000000000043b10332240000000000000000000000449303344c00000000000000000000013a8202391e00000000000000000000000000000000000000000000000000000057e00436ec0000000000000000000000000000000000000000000000000000024030033ad40000000000000000000000589a04361900000000000000000000013f970237dc0000000000000000000000000000000000000000000000000000023f500a39980000000000000000000001399c02360b00000000000000000000023e0b08316500000000000000000000024c2a083ad400000000000000000000005631024b2000000000000000000000000000000000000000000000000000000052ac1438bb00000000000000000000013a1f03364000000000000000000000014fae0549850000000000000000000000577a0c3abd00000000000000000000006e7520564200000000000000000000058bb9186bf600000000000000000000000000000000
def ryZoneCfg_1_sgs : List SubGroupDesc := [⟨4, 16, 2, 60, 10, 5, 16, 78, 16, 88, [3, 4]⟩, ⟨2, 4, 12, 72, 12, 1, 16, 54, 16, 66, [8, 9]⟩, ⟨1, 2, 12, 72, 12, 1, 16, 54, 16, 66, [24]⟩, ⟨2, 4, 10, 60, 10, 1, 16, 78, 16, 88, [5, 12]⟩, ⟨1, 2, 10, 60, 10, 1, 16, 78, 16, 88, [15, 20]⟩, ⟨2, 4, 14, 84, 14, 1, 16, 0, 16, 14, [7]⟩, ⟨1, 2, 16, 96, 16, 1, 9, 146, 15, 114, [16]⟩]
def ryZoneCfg_1 : RYZoneCfg := ⟨ryZoneCfg_1_tbl, 0, 1, false, ryZoneCfg_1_sgs⟩

def ryZoneCfg_2_tbl : Nat := 0x23599082bc8000000000000000000000035a0012c300000000000000000000000000000000000000000000000000000003e7f0328d4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000231f6032e1900000000000000000000000000000000000000000000000000000000000000000000000000000000000000373801307f0000000000000000000000000000000000000000000000000000013274022c18000000000000000000000000000000000000000000000000000000000000000000000000000000000000003d3c023674000000000000000000000132af032ef20000000000000000000000000000000000000000000000000000003eb50234c500000000000000000000003e8c032f40000000000000000000000000000000000000000000000000000000447202373200000000000000000000023644063084000000000000000000000134ed0e2b2200000000000000000000003fcf022f9d0000000000000000000001364a082d6d00000000000000000000000000000000000000000000000000000248950e37bb00000000000000000000004e00084a0d000000000000000000000043b10332240000000000000000000000449303344c00000000000000000000013a8202391e00000000000000000000000000000000000000000000000000000057e00436ec0000000000000000000000000000000000000000000000000000024030033ad40000000000000000000000589a04361900000000000000000000013f970237dc0000000000000000000000000000000000000000000000000000023f500a39980000000000000000000001399c02360b00000000000000000000023e0b08316500000000000000000000024c2a083ad400000000000000000000005631024b2000000000000000000000000000000000000000000000000000000052ac1438bb00000000000000000000013a1f033640000000000000000008a2015c45184c41000000000000000008a2005d0a035140000000000000000008a2007eeb146014000000000000000008a200ad8d188b9d00000000000000000000000000000000
def ryZoneCfg_2_sgs : List SubGroupDesc := [⟨3, 8, 2, 60, 10, 5, 16, 78, 16, 88, [3, 4]⟩, ⟨2, 4, 4, 72, 12, 3, 16, 54, 16, 66, [8]⟩, ⟨1, 2, 12, 72, 12, 1, 16, 54, 16, 66, [9]⟩, ⟨2, 4, 10, 60, 10, 1, 16, 78, 16, 88, [5, 12]⟩, ⟨1, 2, 14, 84, 14, 1, 16, 0, 16, 14, [7]⟩]
def ryZoneCfg_2 : RYZoneCfg := ⟨ryZoneCfg_2_tbl, 0, 1, true, ryZoneCfg_2_sgs⟩

def ryZoneCfg_3_tbl : Nat := 0xd22004c870143cb00000000000000000d22013ad70331df0000000000000000000000000000000000000000000000000d22023470052e5600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d22004b55014981000000000000000000000000000000000000000000000000000000000000000000000000000000000d22004eec0330da0000000000000000000000000000000000000000000000000d2201473a0435de000000000000000000000000000000000000000000000000000000000000000000000000000000000d22013d70092ea700000000000000000d22013b090e373a0000000000000000000000000000000000000000000000000d22013ee007331b00000000000000000d2200507603375c0000000000000000000000000000000000000000000000000d220151600245bc00000000000000000d2200668a024b6200000000000000000d220049d0013e2e00000000000000000d22004e9f07340b00000000000000000d22013e77202c8a0000000000000000000000000000000000000000000000000d22005b580253ea00000000000000000d220053920a36c600000000000000000d22014691033a0400000000000000000d2201442c023dab00000000000000000d22005872014df60000000000000000000000000000000000000000000000000d220063650347c10000000000000000000000000000000000000000000000000d22005d34015bce00000000000000000d220057fe01497100000000000000000d220148b202448c0000000000000000000000000000000000000000000000000d22006fad04519100000000000000000d220050ac0a39c800000000000000000d22006c83184bfb00000000000000000d220075e703570500000000000000000d2202565403549c0000000000000000000000000000000000000000000000000d220062b0034be900000000000000000d220063c12048be000000000000000008a2015c45184c41000000000000000008a2005d0a035140000000000000000008a2007eeb146014000000000000000008a200ad8d188b9d00000000000000000000000000000000
def ryZoneCfg_3_sgs : List SubGroupDesc := [⟨3, 8, 2, 60, 10, 5, 16, 78, 16, 88, [3, 4]⟩, ⟨2, 4, 4, 72, 12, 3, 16, 54, 16, 66, [8]⟩, ⟨1, 2, 12, 72, 12, 1, 16, 54, 16, 66, [9]⟩, ⟨2, 4, 10, 60, 10, 1, 16, 78, 16, 88, [5, 12]⟩, ⟨1, 2, 14, 84, 14, 1, 16, 0, 16, 14, [7]⟩]
def ryZoneCfg_3 : RYZoneCfg := ⟨ryZoneCfg_3_tbl, 3362, 1, true, ryZoneCfg_3_sgs⟩

def ryZoneCfg_4_tbl : Nat := 0xd22004c870143cb00000000000000000d22013ad70331df0000000000000000000000000000000000000000000000000d22023470052e5600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d22004b55014981000000000000000000000000000000000000000000000000000000000000000000000000000000000d22004eec0330da0000000000000000000000000000000000000000000000000d2201473a0435de000000000000000000000000000000000000000000000000000000000000000000000000000000000d22013d70092ea700000000000000000d22013b090e373a0000000000000000000000000000000000000000000000000d22013ee007331b00000000000000000d2200507603375c0000000000000000000000000000000000000000000000000d220151600245bc00000000000000000d2200668a024b6200000000000000000d220049d0013e2e00000000000000000d22004e9f07340b00000000000000000d22013e77202c8a0000000000000000000000000000000000000000000000000d22005b580253ea00000000000000000d220053920a36c600000000000000000d22014691033a0400000000000000000d2201442c023dab00000000000000000d22005872014df60000000000000000000000000000000000000000000000000d220063650347c10000000000000000000000000000000000000000000000000d22005d34015bce00000000000000000d220057fe01497100000000000000000d220148b202448c0000000000000000000000000000000000000000000000000d22006fad04519100000000000000000d220050ac0a39c800000000000000000d22006c83184bfb00000000000000000d220075e703570500000000000000000d2202565403549c0000000000000000000000000000000000000000000000000d220062b0034be900000000000000000d220063c12048be0000000000000000162200749c0363c20000000000000000162204569a0c4904000000000000000016220378b2206e070000000000000000162202b7b0109a6a00000000000000000000000000000000
def ryZoneCfg_4_sgs : List SubGroupDesc := [⟨2, 4, 10, 60, 10, 1, 16, 78, 16, 88, [3, 4]⟩, ⟨1, 2, 12, 72, 12, 1, 16, 54, 16, 66, [8]⟩, ⟨1, 2, 10, 60, 10, 1, 16, 78, 16, 88, [5, 12]⟩]
def ryZoneCfg_4 : RYZoneCfg := ⟨ryZoneCfg_4_tbl, 3362, 1, true, ryZoneCfg_4_sgs⟩

def ryZoneCfg_5_tbl : Nat := 0xd22004c870143cb00000000000000000d22013ad70331df0000000000000000000000000000000000000000000000000d22023470052e5600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d22004b55014981000000000000000000000000000000000000000000000000000000000000000000000000000000000d22004eec0330da0000000000000000000000000000000000000000000000000d2201473a0435de000000000000000000000000000000000000000000000000000000000000000000000000000000000d22013d70092ea700000000000000000d22013b090e373a0000000000000000000000000000000000000000000000000d22013ee007331b00000000000000000d2200507603375c0000000000000000000000000000000000000000000000000d220151600245bc00000000000000000d2200668a024b6200000000000000000d220049d0013e2e00000000000000000d22004e9f07340b00000000000000000d22013e77202c8a0000000000000000000000000000000000000000000000000d22005b580253ea00000000000000000d220053920a36c600000000000000000d22014691033a0400000000000000000d2201442c023dab00000000000000000d22005872014df60000000000000000000000000000000000000000000000000d220063650347c10000000000000000000000000000000000000000000000000d22005d34015bce00000000000000000d220057fe01497100000000000000000d220148b202448c0000000000000000000000000000000000000000000000000d22006fad04519100000000000000000d220050ac0a39c800000000000000000d22006c83184bfb00000000000000000d220075e703570500000000000000000d2202565403549c0000000000000000000000000000000000000000000000000d220062b0034be900000000000000000d220063c12048be00000000000000001f22017fb10a6fad00000000000000001f2200715110563400000000000000001f22039a3504934400000000000000001f2204c75514b3e700000000000000000000000000000000
def ryZoneCfg_5_sgs : List SubGroupDesc := [⟨3, 8, 2, 60, 10, 5, 16, 78, 16, 88, [3, 4]⟩, ⟨1, 2, 12, 72, 12, 1, 16, 54, 16, 66, [8]⟩, ⟨1, 2, 10, 60, 10, 1, 16, 78, 16, 88, [5, 12]⟩]
def ryZoneCfg_5 : RYZoneCfg := ⟨ryZoneCfg_5_tbl, 3362, 1, true, ryZoneCfg_5_sgs⟩

def ryZoneCfg_6_tbl : Nat := 0x23a2004e8b033fbb000000000000000023a2004cb001486400000000000000000000000000000000000000000000000023a20157630a3fa5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023a20048aa0146840000000000000000000000000000000000000000000000000000000000000000000000000000000023a2004f090c46d200000000000000000000000000000000000000000000000023a2014bac02464b0000000000000000000000000000000000000000000000000000000000000000000000000000000023a20050eb024b46000000000000000023a2004a2101469e00000000000000000000000000000000000000000000000023a2005206103e2b000000000000000023a2005447043ec700000000000000000000000000000000000000000000000023a200627203563a000000000000000023a200560814502c000000000000000023a20067d1044226000000000000000023a200514703492e000000000000000023a20051a118502000000000000000000000000000000000000000000000000023a20055660a4a6e000000000000000023a20060d704516a000000000000000023a2005ea501596f000000000000000023a2025a2803589c000000000000000023a20154e40251c200000000000000000000000000000000000000000000000023a200621f045b5000000000000000000000000000000000000000000000000023a2015e530355e2000000000000000023a2014a9103477c000000000000000023a200543a054a6900000000000000000000000000000000000000000000000023a200761d106a5d000000000000000023a200571e014ede000000000000000023a2015dc606525f000000000000000023a2006b840e6179000000000000000023a20175bc0272f100000000000000000000000000000000000000000000000023a203518b104750000000000000000023a20058f0024b0a00000000000000001f22017fb10a6fad00000000000000001f2200715110563400000000000000001f22039a3504934400000000000000001f2204c75514b3e700000000000000000000000000000000
def ryZoneCfg_6_sgs : List SubGroupDesc := [⟨3, 8, 2, 60, 10, 5, 16, 78, 16, 88, [3, 4]⟩, ⟨1, 2, 12, 72, 12, 1, 16, 54, 16, 66, [8]⟩, ⟨1, 2, 10, 60, 10, 1, 16, 78, 16, 88, [5, 12]⟩]
def ryZoneCfg_6 : RYZoneCfg := ⟨ryZoneCfg_6_tbl, 9122, 2, true, ryZoneCfg_6_sgs⟩

def ryZoneCfg_7_tbl : Nat := 0x23a2004e8b033fbb000000000000000023a2004cb001486400000000000000000000000000000000000000000000000023a20157630a3fa5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023a20048aa0146840000000000000000000000000000000000000000000000000000000000000000000000000000000023a2004f090c46d200000000000000000000000000000000000000000000000023a2014bac02464b0000000000000000000000000000000000000000000000000000000000000000000000000000000023a20050eb024b46000000000000000023a2004a2101469e00000000000000000000000000000000000000000000000023a2005206103e2b000000000000000023a2005447043ec700000000000000000000000000000000000000000000000023a200627203563a000000000000000023a200560814502c000000000000000023a20067d1044226000000000000000023a200514703492e000000000000000023a20051a118502000000000000000000000000000000000000000000000000023a20055660a4a6e000000000000000023a20060d704516a000000000000000023a2005ea501596f000000000000000023a2025a2803589c000000000000000023a20154e40251c200000000000000000000000000000000000000000000000023a200621f045b5000000000000000000000000000000000000000000000000023a2015e530355e2000000000000000023a2014a9103477c000000000000000023a200543a054a6900000000000000000000000000000000000000000000000023a200761d106a5d000000000000000023a200571e014ede000000000000000023a2015dc606525f000000000000000023a2006b840e6179000000000000000023a20175bc0272f100000000000000000000000000000000000000000000000023a203518b104750000000000000000023a20058f0024b0a00000000000000002ca20091df2085e900000000000000002ca200859318605f00000000000000002ca200d03503c07500000000000000002ca200ef3804e52f00000000000000000000000000000000
def ryZoneCfg_7_sgs : List SubGroupDesc := [⟨2, 4, 10, 60, 10, 1, 16, 78, 16, 88, [3, 4]⟩]
def ryZoneCfg_7 : RYZoneCfg := ⟨ryZoneCfg_7_tbl, 9122, 2, true, ryZoneCfg_7_sgs⟩

def ryZoneCfg_8_tbl : Nat := 0x31220047b1043cd7000000000000000031220055360c489b000000000000000000000000000000000000000000000000312200633b10569000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003122014d780c4598000000000000000000000000000000000000000000000000000000000000000000000000000000003122004fac023ee800000000000000000000000000000000000000000000000031220248c70c42d70000000000000000000000000000000000000000000000000000000000000000000000000000000031220055ce0c4b2700000000000000003122005d3f0344010000000000000000000000000000000000000000000000003122015491024d2e000000000000000031220059cd02529200000000000000000000000000000000000000000000000031220156f003498f000000000000000031220256e8044fa300000000000000003122025a940357ec000000000000000031220054bc0144b1000000000000000031220059df0941290000000000000000000000000000000000000000000000003122005b2704460d00000000000000003122005ecf1856ce00000000000000003122006666015e0c0000000000000000312200752403701000000000000000003122016dba0458fc0000000000000000000000000000000000000000000000003122006d2303591200000000000000000000000000000000000000000000000031220088a1075d950000000000000000312201588a14426c0000000000000000312200626f0251580000000000000000000000000000000000000000000000003122007eb3096ffa00000000000000003122005ee10159c7000000000000000031220063a502601c0000000000000000312201755609579b000000000000000031220097ea046eeb0000000000000000000000000000000000000000000000003122007bed207bad0000000000000000312200648c1445ef00000000000000002ca20091df2085e900000000000000002ca200859318605f00000000000000002ca200d03503c07500000000000000002ca200ef3804e52f00000000000000000000000000000000
def ryZoneCfg_8_sgs : List SubGroupDesc := [⟨2, 4, 10, 60, 10, 1, 16, 78, 16, 88, [3, 4]⟩]
def ryZoneCfg_8 : RYZoneCfg := ⟨ryZoneCfg_8_tbl, 12578, 4, true, ryZoneCfg_8_sgs⟩

structure RYPreCtx where
  ectx : Expand2754Ctx
  rt : RemTree
  kctx : KnotZoneCtx
  m16 : List (Nat × Nat)
  m16k : Nat
  m4k1 : Nat
  c512 : Nat
  m512 : Nat
  c64 : Nat
  m64m : Nat
  c8 : Nat
  m8m : Nat
  mask16 : Nat
  mBit16 : Nat
  sgs_0 : List SubGroupPre
  sgs_1 : List SubGroupPre
  sgs_2 : List SubGroupPre
  sgs_3 : List SubGroupPre
  sgs_4 : List SubGroupPre
  sgs_5 : List SubGroupPre
  sgs_6 : List SubGroupPre
  sgs_7 : List SubGroupPre
  sgs_8 : List SubGroupPre

def mkRYPreCtx : RYPreCtx :=
  ⟨mkExpand2754Ctx,
   mkRemTree maxModLeaves,
   mkKnotZoneCtx,
   masks13to64_16,
   Nat.sub (Nat.shiftLeft 1 16384) 1,
   Nat.sub (Nat.shiftLeft 1 4096) 1,
   repK 3 1 6144,
   repK 7 (Nat.sub (Nat.shiftLeft 1 512) 1) 6656,
   repK 3 1 768,
   repK 10 (Nat.sub (Nat.shiftLeft 1 64) 1) 832,
   repK 3 1 96,
   repK 13 (Nat.sub (Nat.shiftLeft 1 8) 1) 104,
   mask8_13 16,
   Nat.sub (Nat.shiftLeft 1 65536) 1,
   ryZoneCfg_0_sgs.map mkSubGroupPre,
   ryZoneCfg_1_sgs.map mkSubGroupPre,
   ryZoneCfg_2_sgs.map mkSubGroupPre,
   ryZoneCfg_3_sgs.map mkSubGroupPre,
   ryZoneCfg_4_sgs.map mkSubGroupPre,
   ryZoneCfg_5_sgs.map mkSubGroupPre,
   ryZoneCfg_6_sgs.map mkSubGroupPre,
   ryZoneCfg_7_sgs.map mkSubGroupPre,
   ryZoneCfg_8_sgs.map mkSubGroupPre⟩

def walkPreSuper {α : Sort u} (pc : RYPreCtx) (sp16 : Nat → Nat) :
    Nat → Nat → Nat → Nat → SuperState → (SuperState → Bool → α) → α :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → SuperState → (SuperState → Bool → α) → α)
    (fun blk c1 c5 s k =>
      let kStart := Nat.mul blk 65536
      forceNat (Nat.xor pc.mBit16 (Nat.land c1 pc.mBit16)) fun s1 =>
      forceNat (Nat.xor pc.mBit16 (Nat.land c5 pc.mBit16)) fun s5 =>
      forceNat (sp16 s1) fun p1 =>
      forceNat (sp16 s5) fun p5 =>
      v4_accumSuperPF pc.ectx pc.rt pc.kctx.maskTop5 kStart 65536 p1 p5 s k)
    (fun d ih blk c1 c5 s k =>
      let half := Nat.shiftLeft 1 d
      let halfBits := Nat.mul half 65536
      forceNat (Nat.sub (Nat.shiftLeft 1 halfBits) 1) fun hMask =>
      forceNat (Nat.land c1 hMask) fun c1L =>
      forceNat (Nat.shiftRight c1 halfBits) fun c1R =>
      forceNat (Nat.land c5 hMask) fun c5L =>
      forceNat (Nat.shiftRight c5 halfBits) fun c5R =>
      brk (ih blk c1L c5L s fun s1 ok1 =>
        Bool.rec (k s1 false) (brk (ih (Nat.add blk half) c1R c5R s1 k)) ok1))

def runPreSuperMulti {α : Sort u} (pc : RYPreCtx) (sp16 : Nat → Nat) (pats : List (Nat × Nat × Nat × Nat)) :
    Nat → Nat → SuperState → (SuperState → Bool → α) → α :=
  Nat.rec (motive := fun _ => Nat → SuperState → (SuperState → Bool → α) → α)
    (fun _ s k => k s true)
    (fun _ ih blk s k =>
      markFourPat2Branch 2097152 (Nat.mul blk 65536) pats fun c10 c11 c12 c13 c50 c51 c52 c53 =>
      walkPreSuper pc sp16 5 blk c10 c50 s fun s1 ok1 =>
      Bool.rec (k s1 false)
        (walkPreSuper pc sp16 5 (Nat.add blk 32) c11 c51 s1 fun s2 ok2 =>
         Bool.rec (k s2 false)
           (walkPreSuper pc sp16 5 (Nat.add blk 64) c12 c52 s2 fun s3 ok3 =>
            Bool.rec (k s3 false)
              (walkPreSuper pc sp16 5 (Nat.add blk 96) c13 c53 s3 fun s4 ok4 =>
               Bool.rec (k s4 false) (brk (ih (Nat.add blk 128) s4 k)) ok4)
              ok3)
           ok2)
        ok1)

def checkPreSuperN (pc : RYPreCtx) (n baseBlk : Nat) (st dest : SuperState) : Bool :=
  let sp16 := spread16_noC4k pc.m16k pc.m4k1 pc.c512 pc.m512 pc.c64 pc.m64m pc.c8 pc.m8m pc.mask16
  withSeedsPat 2097152 seeds2160 fun pats =>
  runPreSuperMulti pc sp16 pats n baseBlk st fun last ok =>
    ok && leSuper28 pc.kctx.h64_2754 pc.kctx.maskTop5 last dest

def walkSuper64F {α : Sort u} (cfg : RYZoneCfg) (pc : RYPreCtx) (sgs : List SubGroupPre) (sp16 : Nat → Nat) :
    Nat → Nat → Nat → Nat → SuperState → (SuperState → Bool → α) → α :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → SuperState → (SuperState → Bool → α) → α)
    (fun blk c1 c5 s k =>
      let kStart := Nat.mul blk 65536
      forceNat (Nat.xor pc.mBit16 (Nat.land c1 pc.mBit16)) fun s1 =>
      forceNat (Nat.xor pc.mBit16 (Nat.land c5 pc.mBit16)) fun s5 =>
      forceNat (sp16 s1) fun p1 =>
      forceNat (sp16 s5) fun p5 =>
      let subOk := Bool.rec true (checkSubKnots64F cfg.tbl64 cfg.bin16Only pc.m16 sgs blk s p1 p5) (Nat.ble firstBlock blk)
      Bool.rec
        (k s false)
        (v4_accumSuperPF pc.ectx pc.rt pc.kctx.maskTop5 kStart 65536 p1 p5 s fun s' okAcc =>
          Bool.rec
            (k s' false)
            (let nextBlk := Nat.add blk 1
             Bool.rec
               (k s' true)
               (Bool.rec (k s' false) (k s' true)
                 (checkKnot64F cfg.tbl64 cfg.jBaseSup cfg.kSupBig pc.kctx (Nat.sub nextBlk firstBlock) s'))
               (Nat.ble firstBlock nextBlk))
            okAcc)
        subOk)
    (fun d ih blk c1 c5 s k =>
      let half := Nat.shiftLeft 1 d
      let halfBits := Nat.mul half 65536
      forceNat (Nat.sub (Nat.shiftLeft 1 halfBits) 1) fun hMask =>
      forceNat (Nat.land c1 hMask) fun c1L =>
      forceNat (Nat.shiftRight c1 halfBits) fun c1R =>
      forceNat (Nat.land c5 hMask) fun c5L =>
      forceNat (Nat.shiftRight c5 halfBits) fun c5R =>
      brk (ih blk c1L c5L s fun s1 ok1 =>
        Bool.rec (k s1 false) (brk (ih (Nat.add blk half) c1R c5R s1 k)) ok1))

def checkSuperZone128 (cfg : RYZoneCfg) (pc : RYPreCtx) (sgs : List SubGroupPre)
    (baseBlk : Nat) (st dest : SuperState) : Bool :=
  let initOk := Bool.rec true (checkKnot64F cfg.tbl64 cfg.jBaseSup cfg.kSupBig pc.kctx (Nat.sub baseBlk firstBlock) st) (Nat.ble firstBlock baseBlk)
  Bool.rec
    false
    (let sp16 := spread16_noC4k pc.m16k pc.m4k1 pc.c512 pc.m512 pc.c64 pc.m64m pc.c8 pc.m8m pc.mask16
     withSeedsPat 2097152 seeds2160 fun pats =>
     markFourPat2Branch 2097152 (Nat.mul baseBlk 65536) pats fun c10 c11 c12 c13 c50 c51 c52 c53 =>
     walkSuper64F cfg pc sgs sp16 5 baseBlk c10 c50 st fun s1 ok1 =>
     Bool.rec false
       (walkSuper64F cfg pc sgs sp16 5 (Nat.add baseBlk 32) c11 c51 s1 fun s2 ok2 =>
        Bool.rec false
          (walkSuper64F cfg pc sgs sp16 5 (Nat.add baseBlk 64) c12 c52 s2 fun s3 ok3 =>
           Bool.rec false
             (walkSuper64F cfg pc sgs sp16 5 (Nat.add baseBlk 96) c13 c53 s3 fun last ok4 =>
              ok4 && leSuper28 pc.kctx.h64_2754 pc.kctx.maskTop5 last dest)
             ok3)
          ok2)
       ok1)
    initOk

def checkSuperZoneTail80 (cfg : RYZoneCfg) (pc : RYPreCtx) (sgs : List SubGroupPre)
    (st dest : SuperState) : Bool :=
  Bool.rec
    false
    (let sp16 := spread16_noC4k pc.m16k pc.m4k1 pc.c512 pc.m512 pc.c64 pc.m64m pc.c8 pc.m8m pc.mask16
     markOne2Branch 4194304 (Nat.mul 23168 65536) seeds2160 fun c10 c50 =>
     walkSuper64F cfg pc sgs sp16 6 23168 c10 c50 st fun s2 ok2 =>
     Bool.rec false
       (markOne2Branch 1048576 (Nat.mul 23232 65536) seeds2160 fun c11 c51 =>
        walkSuper64F cfg pc sgs sp16 4 23232 c11 c51 s2 fun last ok3 =>
          ok3 && leSuper28 pc.kctx.h64_2754 pc.kctx.maskTop5 last dest)
       ok2)
    (checkKnot64F cfg.tbl64 cfg.jBaseSup cfg.kSupBig pc.kctx (Nat.sub 23168 firstBlock) st)

end

end Conjectures.Goldbach.BmorPsiPerQSmall

