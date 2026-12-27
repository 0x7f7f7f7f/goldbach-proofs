import Conjectures.Goldbach.BmorPsiPerQSmall.LowRY0D

namespace Conjectures.Goldbach.BmorPsiPerQSmall

noncomputable section

universe u

def rotW13ZeroSkip (H m u sh : Nat) : Nat :=
  Bool.rec (rotW 13 H m u sh) u (Nat.beq sh 0)

inductive FastRemTree where
  | leafComb (H m sh5 bp1 : Nat)
  | leafTwo (H m bp1 bp5 : Nat)
  | node (m : Nat) (l r : FastRemTree)

def mkFastRemTree : RemTree → FastRemTree
  | .leaf lf m =>
    let bp1 := Nat.add (Nat.mul 10368 lf.bin1) (Nat.mul 13 lf.off1)
    Bool.rec
      (.leafTwo lf.H m bp1 (Nat.add (Nat.mul 10368 lf.bin5) (Nat.mul 13 lf.off5)))
      (.leafComb lf.H m lf.sh5 bp1)
      lf.isComb
  | .node m l r => .node m (mkFastRemTree l) (mkFastRemTree r)

def evalFastRemTree (kStart : Nat) : FastRemTree → Nat → Nat → Nat
  | .leafComb H m sh5 bp1, x1, x5 =>
    let sh := Nat.mod kStart H
    forceNat (Nat.mod x1 m) fun u1 =>
    forceNat (Nat.mod x5 m) fun u5 =>
    forceNat (Nat.add u1 (rotW 13 H m u5 sh5)) fun vc =>
    forceNat (rotW 13 H m vc sh) fun vr =>
    Nat.shiftLeft vr bp1
  | .leafTwo H m bp1 bp5, x1, x5 =>
    let sh := Nat.mod kStart H
    forceNat (Nat.mod x1 m) fun u1 =>
    forceNat (Nat.mod x5 m) fun u5 =>
    forceNat (rotW13ZeroSkip H m u1 sh) fun vr1 =>
    forceNat (rotW13ZeroSkip H m u5 sh) fun vr5 =>
    Nat.add (Nat.shiftLeft vr1 bp1) (Nat.shiftLeft vr5 bp5)
  | .node m l r, x1, x5 =>
    forceNat (Nat.mod x1 m) fun y1 =>
    forceNat (Nat.mod x5 m) fun y5 =>
    forceNat (evalFastRemTree kStart l y1 y5) fun vl =>
    forceNat (evalFastRemTree kStart r y1 y5) fun vr =>
    Nat.add vl vr

def v4_accumSuperPFast {α : Sort u} (ectx : Expand2754Ctx) (frt : FastRemTree) (maskTop5 : Nat)
    (kStart len p1 p5 : Nat) (st : SuperState) (k : SuperState → Bool → α) : α :=
  let a := maxFast (Nat.mul 6 kStart) 2161
  let b := Nat.add (Nat.mul 6 (Nat.sub (Nat.add kStart len) 1)) 5
  forceNat (ryLogLo a) fun llo =>
  forceNat (ryLogHi b) fun lhi =>
  forceNat (evalFastRemTree kStart frt p1 p5) fun vAll =>
  forceNat (v4_expandSuper2754 ectx vAll) fun cAll =>
  forceNat (Nat.add st.lo (Nat.mul cAll llo)) fun lo' =>
  forceNat (Nat.add st.hi (Nat.mul cAll lhi)) fun hi' =>
  let ok := Nat.beq (Nat.land lo' maskTop5) 0 && Nat.beq (Nat.land hi' maskTop5) 0
  k ⟨lo', hi'⟩ ok

def fold64FastGo (bits mask : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | k + 1, v, acc =>
    forceNat (Nat.add acc (Nat.land v mask)) fun acc' =>
    Bool.rec
      (forceNat (Nat.shiftRight v bits) fun v' => fold64FastGo bits mask k v' acc')
      acc'
      (Nat.beq k 0)

def fold64Fast (bits mask m v : Nat) : Nat :=
  match m with
  | 0 => 0
  | 1 => Nat.land v mask
  | 2 =>
    forceNat (Nat.land v mask) fun a0 =>
    forceNat (Nat.shiftRight v bits) fun v1 =>
    Nat.add a0 (Nat.land v1 mask)
  | 3 =>
    forceNat (Nat.land v mask) fun a0 =>
    forceNat (Nat.shiftRight v bits) fun v1 =>
    forceNat (Nat.add a0 (Nat.land v1 mask)) fun a1 =>
    forceNat (Nat.shiftRight v1 bits) fun v2 =>
    Nat.add a1 (Nat.land v2 mask)
  | k + 1 =>
    forceNat (Nat.land v mask) fun a0 =>
    forceNat (Nat.shiftRight v bits) fun v1 =>
    fold64FastGo bits mask k v1 a0

def expand13to64_H2 (v : Nat) : Nat :=
  let lo := Nat.land v 0x1fff
  Nat.lor lo (Nat.shiftLeft (Nat.xor v lo) 51)

def expand13to64_H4 (m0_2 v : Nat) : Nat :=
  let lo1 := Nat.land v 0x3ffffff
  forceNat (Nat.lor lo1 (Nat.shiftLeft (Nat.xor v lo1) 102)) fun a1 =>
  let lo0 := Nat.land a1 m0_2
  Nat.lor lo0 (Nat.shiftLeft (Nat.xor a1 lo0) 51)

def expand13to64Unrolled (m3 m2 m1 m0 v : Nat) : Nat :=
  let lo3 := Nat.land v m3
  forceNat (Nat.lor lo3 (Nat.shiftLeft (Nat.xor v lo3) 408)) fun a3 =>
  let lo2 := Nat.land a3 m2
  forceNat (Nat.lor lo2 (Nat.shiftLeft (Nat.xor a3 lo2) 204)) fun a2 =>
  let lo1 := Nat.land a2 m1
  forceNat (Nat.lor lo1 (Nat.shiftLeft (Nat.xor a2 lo1) 102)) fun a1 =>
  let lo0 := Nat.land a1 m0
  Nat.lor lo0 (Nat.shiftLeft (Nat.xor a1 lo0) 51)

def extractParentFast (b16 top8 : Nat) (is16 : Bool) (sh maskHp : Nat) : Nat :=
  Nat.land (Nat.shiftRight (Bool.rec top8 b16 is16) sh) maskHp

structure BudEntry where
  b0 : Nat
  s1 : Nat
  b1 : Nat
  s2 : Nat
  jBase : Nat
  den1 : Nat

def mkBudEntry (tbl64 phi : Nat) : BudEntry :=
  let p := budR64Params tbl64 phi
  ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2, Nat.mul phi mDen⟩

def budEntryEq (a b : BudEntry) : Bool :=
  Nat.beq a.b0 b.b0 && Nat.beq a.s1 b.s1 && Nat.beq a.b1 b.b1 &&
  Nat.beq a.s2 b.s2 && Nat.beq a.jBase b.jBase && Nat.beq a.den1 b.den1

def evalBudVal (be : BudEntry) (j : Nat) : Nat :=
  bud2PF be.b0 be.s1 be.b1 be.s2 (Nat.sub j be.jBase)

def evalBudBounds1 (be : BudEntry) (j num1 : Nat) : Nat × Nat × Bool :=
  let bud := evalBudVal be j
  forceNat (Nat.div num1 be.den1) fun cLo =>
  let bSc := Nat.shiftLeft bud 28
  forceNat (Nat.sub (Nat.add cLo 1) bSc) fun loB =>
  forceNat (Nat.add cLo bSc) fun hiB =>
  (loB, hiB, Nat.blt hiB (Nat.shiftLeft 1 63))

structure NmFoldGroup where
  Hq : Nat
  bits : Nat
  m : Nat
  mod64 : Nat
  items : List NonMaxPre

structure NmParentGroup where
  P : Nat
  Hp : Nat
  pComb : Bool
  bin1Is16 : Bool
  sh1 : Nat
  bin5Is16 : Bool
  sh5 : Nat
  maskHp : Nat
  folds : List NmFoldGroup

def mkNmFoldGroups : List NonMaxPre → List NmFoldGroup
  | [] => []
  | p :: rest =>
    let fgs := mkNmFoldGroups rest
    let Hq := p.nm.Hq
    let m := p.nm.m
    let rec ins : List NmFoldGroup → List NmFoldGroup
      | [] => [⟨Hq, Nat.mul 64 Hq, m, p.mod64, [p]⟩]
      | g :: gs =>
        if Nat.beq g.Hq Hq && Nat.beq g.m m && Nat.beq g.mod64 p.mod64 then
          ⟨g.Hq, g.bits, g.m, g.mod64, p :: g.items⟩ :: gs
        else g :: ins gs
    ins fgs

def mkNmParentGroups : List NonMaxPre → List (Nat × List NonMaxPre)
  | [] => []
  | p :: rest =>
    let pgs := mkNmParentGroups rest
    let rec ins : List (Nat × List NonMaxPre) → List (Nat × List NonMaxPre)
      | [] => [(p.nm.P, [p])]
      | g :: gs =>
        if Nat.beq g.1 p.nm.P then (g.1, p :: g.2) :: gs
        else g :: ins gs
    ins pgs

def binLocalShift (bin off : Nat) : Bool × Nat :=
  if Nat.beq bin 16 then (true, Nat.mul 64 off)
  else (false, Nat.add (Nat.mul 10368 (Nat.sub bin 8)) (Nat.mul 64 off))

def buildNmGroups (nms : List NonMaxPre) : List NmParentGroup :=
  (mkNmParentGroups nms).filterMap fun (_, items) =>
    match items with
    | [] => none
    | p0 :: _ =>
      let s1 := binLocalShift p0.nm.bin1 p0.nm.off1
      let s5 := binLocalShift p0.nm.bin5 p0.nm.off5
      some ⟨p0.nm.P, p0.nm.Hp, p0.nm.pComb, s1.1, s1.2, s5.1, s5.2, p0.maskHp, mkNmFoldGroups items⟩

def NmParentGroup.flatten (pg : NmParentGroup) : List NonMaxPre :=
  pg.folds.flatMap NmFoldGroup.items

structure RYFastCtx where
  m3k : Nat
  m6k : Nat
  m13k : Nat
  m26k : Nat
  m53k : Nat
  m106k : Nat
  m213k : Nat
  m426k : Nat
  frt : FastRemTree
  e13_m3 : Nat
  e13_m2 : Nat
  e13_m1 : Nat
  e13_m0 : Nat
  e13_h4_m0 : Nat
  nmGroups : List NmParentGroup
  nmSmallGroups : List NmParentGroup

def extractM16Masks : List (Nat × Nat) → Nat × Nat × Nat × Nat
  | [(_, m3), (_, m2), (_, m1), (_, m0)] => (m3, m2, m1, m0)
  | _ => (0, 0, 0, 0)

def mkRYFastCtx (pc : RYPreCtx) : RYFastCtx :=
  let (em3, em2, em1, em0) := extractM16Masks pc.m16
  ⟨Nat.sub (Nat.shiftLeft 1 3328) 1,
   Nat.sub (Nat.shiftLeft 1 6656) 1,
   Nat.sub (Nat.shiftLeft 1 13312) 1,
   Nat.sub (Nat.shiftLeft 1 26624) 1,
   Nat.sub (Nat.shiftLeft 1 53248) 1,
   Nat.sub (Nat.shiftLeft 1 106496) 1,
   Nat.sub (Nat.shiftLeft 1 212992) 1,
   Nat.sub (Nat.shiftLeft 1 425984) 1,
   mkFastRemTree pc.rt,
   em3, em2, em1, em0,
   Nat.lor 0x1fff (Nat.shiftLeft 0x1fff 128),
   buildNmGroups pc.kctx.nmAll,
   buildNmGroups pc.kctx.nmSmall⟩

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
def ryFastSub : Subtype (fun c : RYFastCtx => c = mkRYFastCtx ryPreSub.1) := by
  refine Subtype.mk ?v ?h; case h => conv => rhs; reduce

def expand13to64Dispatch (fc : RYFastCtx) (H v : Nat) : Nat :=
  if Nat.beq H 2 then expand13to64_H2 v
  else if Nat.beq H 4 then expand13to64_H4 fc.e13_h4_m0 v
  else expand13to64Unrolled fc.e13_m3 fc.e13_m2 fc.e13_m1 fc.e13_m0 v

structure PhiBandItem where
  phi : Nat
  be : BudEntry
  shBase : Nat
  localSh : Nat
  cMask : Nat

def PhiBandItem.toCompact (it : PhiBandItem) : PhiCompactMask :=
  ⟨it.phi, Nat.add it.shBase it.localSh, it.cMask⟩

structure PhiBandsFast where
  band0 : List PhiBandItem
  band1 : List PhiBandItem
  band2 : List PhiBandItem
  band3 : List PhiBandItem
  bandWide : List PhiBandItem

def PhiBandsFast.allItems (pb : PhiBandsFast) : List PhiBandItem :=
  pb.band0 ++ pb.band1 ++ pb.band2 ++ pb.band3 ++ pb.bandWide

def mkPhiBandsFast (tbl64 : Nat) (pcs : List PhiCompactMask) : PhiBandsFast :=
  let mkIt (shB : Nat) (e : PhiCompactMask) : PhiBandItem :=
    ⟨e.phi, mkBudEntry tbl64 e.phi, shB, Nat.sub e.sh shB, e.cMask⟩
  let isWide (e : PhiCompactMask) : Bool := Nat.beq e.phi 48 || Nat.beq e.phi 60
  let narrow := pcs.filter (fun e => !isWide e)
  let wide := (pcs.filter isWide).map (mkIt 0)
  let b0 := (narrow.filter (fun e => Nat.blt e.sh 44032)).map (mkIt 0)
  let b1 := (narrow.filter (fun e => Nat.ble 44032 e.sh && Nat.blt e.sh 88064)).map (mkIt 44032)
  let b2 := (narrow.filter (fun e => Nat.ble 88064 e.sh && Nat.blt e.sh 132096)).map (mkIt 88064)
  let b3 := (narrow.filter (fun e => Nat.ble 132096 e.sh)).map (mkIt 132096)
  ⟨b0, b1, b2, b3, wide⟩

structure NmBuds13 where
  b2 : BudEntry
  b4 : BudEntry
  b6 : BudEntry
  b8 : BudEntry
  b10 : BudEntry
  b12 : BudEntry
  b16 : BudEntry
  b18 : BudEntry
  b20 : BudEntry
  b22 : BudEntry
  b24 : BudEntry
  b28 : BudEntry
  b30 : BudEntry

def mkNmBuds13 (tbl64 : Nat) : NmBuds13 :=
  ⟨mkBudEntry tbl64 2, mkBudEntry tbl64 4, mkBudEntry tbl64 6, mkBudEntry tbl64 8,
   mkBudEntry tbl64 10, mkBudEntry tbl64 12, mkBudEntry tbl64 16, mkBudEntry tbl64 18,
   mkBudEntry tbl64 20, mkBudEntry tbl64 22, mkBudEntry tbl64 24, mkBudEntry tbl64 28,
   mkBudEntry tbl64 30⟩

structure NmEval13 where
  e2 : Nat × Nat × Bool
  e4 : Nat × Nat × Bool
  e6 : Nat × Nat × Bool
  e8 : Nat × Nat × Bool
  e10 : Nat × Nat × Bool
  e12 : Nat × Nat × Bool
  e16 : Nat × Nat × Bool
  e18 : Nat × Nat × Bool
  e20 : Nat × Nat × Bool
  e22 : Nat × Nat × Bool
  e24 : Nat × Nat × Bool
  e28 : Nat × Nat × Bool
  e30 : Nat × Nat × Bool

def evalNmBuds13 (nb : NmBuds13) (j num1 : Nat) : NmEval13 :=
  ⟨evalBudBounds1 nb.b2 j num1,
   evalBudBounds1 nb.b4 j num1,
   evalBudBounds1 nb.b6 j num1,
   evalBudBounds1 nb.b8 j num1,
   evalBudBounds1 nb.b10 j num1,
   evalBudBounds1 nb.b12 j num1,
   evalBudBounds1 nb.b16 j num1,
   evalBudBounds1 nb.b18 j num1,
   evalBudBounds1 nb.b20 j num1,
   evalBudBounds1 nb.b22 j num1,
   evalBudBounds1 nb.b24 j num1,
   evalBudBounds1 nb.b28 j num1,
   evalBudBounds1 nb.b30 j num1⟩

def evalNmBudsSmall (nb : NmBuds13) (j num1 : Nat) : NmEval13 :=
  let z : Nat × Nat × Bool := (0, 0, false)
  ⟨evalBudBounds1 nb.b2 j num1,
   evalBudBounds1 nb.b4 j num1,
   evalBudBounds1 nb.b6 j num1,
   evalBudBounds1 nb.b8 j num1,
   z, z, z, z, z, z, z, z, z⟩

def getNmEval (phi : Nat) (ev : NmEval13) : Nat × Nat × Bool :=
  match phi with
  | 2 => ev.e2 | 4 => ev.e4 | 6 => ev.e6 | 8 => ev.e8
  | 10 => ev.e10 | 12 => ev.e12 | 16 => ev.e16 | 18 => ev.e18
  | 20 => ev.e20 | 22 => ev.e22 | 24 => ev.e24 | 28 => ev.e28
  | _ => ev.e30

structure SubGroupFast where
  sg : SubGroupPre
  foldBits : Nat
  foldMask : Nat
  bin1Is16 : Bool
  sh1 : Nat
  bin5Is16 : Bool
  sh5 : Nat
  shAlwaysZero : Bool

def mkSubGroupFast (sg : SubGroupPre) : SubGroupFast :=
  let g := sg.g
  let s1 := binLocalShift g.bin1 g.off1
  let s5 := binLocalShift g.bin5 g.off5
  let shZero := Nat.beq (Nat.mod 65536 g.H) 0 && Nat.beq (Nat.mod (Nat.div 65536 g.sD) g.H) 0
  ⟨sg, Nat.mul 64 g.H, Nat.sub (Nat.shiftLeft 1 (Nat.mul 64 g.H)) 1, s1.1, s1.2, s5.1, s5.2, shZero⟩

structure SubLevelFast where
  dLog : Nat
  sD : Nat
  step : Nat
  mDS : Nat
  need2 : Bool
  need4 : Bool
  need6 : Bool
  need8 : Bool
  groups : List SubGroupFast

def mkSubLevelFast (dLog : Nat) (sgs : List SubGroupPre) : Option SubLevelFast :=
  let gs := (sgs.filter (fun sg => Nat.beq sg.g.dLog dLog)).map mkSubGroupFast
  match gs with
  | [] => none
  | g0 :: _ =>
    let sD := g0.sg.g.sD
    let step := Nat.div 65536 sD
    let mDS := Nat.mul (Nat.mul sD sD) mDen
    let hasPhi (phi : Nat) : Bool := gs.any (fun gf => gf.sg.checks.any (fun sc => Nat.beq sc.phi phi))
    some ⟨dLog, sD, step, mDS, hasPhi 2, hasPhi 4, hasPhi 6, hasPhi 8, gs⟩

structure RYZoneFastCfg where
  tbl64 : Nat
  jBaseSup : Nat
  kSupBig : Nat
  bin16Only : Bool
  maxDLog : Nat
  crtL : Nat
  crtK4 : Nat
  crtK8 : Nat
  crtK16 : Nat
  phiBands : PhiBandsFast
  nmBuds : NmBuds13
  subLevels : List SubLevelFast

def mkRYZoneFastCfg (pc : RYPreCtx) (cfg : RYZoneCfg) (sgs : List SubGroupPre)
    (maxDLog crtL crtK4 crtK8 crtK16 : Nat) : RYZoneFastCfg :=
  let lvls := ([4, 3, 2, 1].filterMap (fun d => mkSubLevelFast d sgs))
  ⟨cfg.tbl64, cfg.jBaseSup, cfg.kSupBig, cfg.bin16Only, maxDLog, crtL, crtK4, crtK8, crtK16,
   mkPhiBandsFast cfg.tbl64 pc.kctx.phiCompact,
   mkNmBuds13 cfg.tbl64,
   lvls⟩

def crt01_L : Nat := 0x100000080000040000018000009000002c00000d000003400000c0000024000004ffffffffffffafffffdbfffff3fffffcbfffff2fffffd3fffff6fffffe7fffffbffffff7ffffff
def crt01_K4 : Nat := 0x100000080000040000014000007000001c0000070000014000002ffffffffffffcfffffebfffff8fffffe3fffff9fffffebfffffbffffff7ffffff00000000000000000000000000
def crt01_K8 : Nat := 0x100000080000030000014000007000002400000b000002c00000a00000200000050000003fffffcfffffe3fffff6fffffd3fffff4fffffd7fffff7fffffe7fffffbffffff7ffffff
def crt01_K16 : Nat := 0x100000080000040000018000008000002800000b00000280000080000014000000ffffff3fffff8fffffdbfffff5fffffd7fffff6fffffe3fffffaffffff3fffffeffffffc000000

def crt23_L : Nat := 0x10000008000003000001000000500000140000040000007ffffffffffff7fffffbfffffebfffffafffffeffffffcffffff7ffffff
def crt23_K4 : Nat := 0x1000000800000300000100000040000010000001ffffffffffffeffffff3fffffbfffffeffffffcffffff7fffffeffffffc000000
def crt23_K8 : Nat := 0x10000004000001000000400000200000080000020000004000000ffffffffffffeffffff7fffffdffffff7fffffdffffffbffffff
def crt23_K16 : Nat := 0x10000000000000

def crt45_L : Nat := 0x100000040000010000004000000ffffffffffffeffffffbfffffeffffffbffffff
def crt45_K4 : Nat := 0x10000000000000000000000000000000000000000000000000000
def crt45_K8 : Nat := 0x100000000000000000000000000fffffffffffffffffffffffffffffffffffffff
def crt45_K16 : Nat := 0x10000000000000

def crt78_L : Nat := 0x3ffffffffffffffffffffffffffffffff
def crt78_K4 : Nat := 0x40000000000000000000
def crt78_K8 : Nat := 0x4000000
def crt78_K16 : Nat := 0x10000000000000

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
def ryZFast_0Sub : Subtype (fun z : RYZoneFastCfg => z = mkRYZoneFastCfg ryPreSub.1 ryZoneCfg_0 ryPreSub.1.sgs_0 4 crt01_L crt01_K4 crt01_K8 crt01_K16) := by
  refine Subtype.mk ?v ?h; case h => conv => rhs; reduce

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
def ryZFast_1Sub : Subtype (fun z : RYZoneFastCfg => z = mkRYZoneFastCfg ryPreSub.1 ryZoneCfg_1 ryPreSub.1.sgs_1 4 crt01_L crt01_K4 crt01_K8 crt01_K16) := by
  refine Subtype.mk ?v ?h; case h => conv => rhs; reduce

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
def ryZFast_2Sub : Subtype (fun z : RYZoneFastCfg => z = mkRYZoneFastCfg ryPreSub.1 ryZoneCfg_2 ryPreSub.1.sgs_2 3 crt23_L crt23_K4 crt23_K8 crt23_K16) := by
  refine Subtype.mk ?v ?h; case h => conv => rhs; reduce

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
def ryZFast_3Sub : Subtype (fun z : RYZoneFastCfg => z = mkRYZoneFastCfg ryPreSub.1 ryZoneCfg_3 ryPreSub.1.sgs_3 3 crt23_L crt23_K4 crt23_K8 crt23_K16) := by
  refine Subtype.mk ?v ?h; case h => conv => rhs; reduce

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
def ryZFast_4Sub : Subtype (fun z : RYZoneFastCfg => z = mkRYZoneFastCfg ryPreSub.1 ryZoneCfg_4 ryPreSub.1.sgs_4 2 crt45_L crt45_K4 crt45_K8 crt45_K16) := by
  refine Subtype.mk ?v ?h; case h => conv => rhs; reduce

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
def ryZFast_5Sub : Subtype (fun z : RYZoneFastCfg => z = mkRYZoneFastCfg ryPreSub.1 ryZoneCfg_5 ryPreSub.1.sgs_5 3 crt45_L crt45_K4 crt45_K8 crt45_K16) := by
  refine Subtype.mk ?v ?h; case h => conv => rhs; reduce

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
def ryZFast_6Sub : Subtype (fun z : RYZoneFastCfg => z = mkRYZoneFastCfg ryPreSub.1 ryZoneCfg_6 ryPreSub.1.sgs_6 3 crt45_L crt45_K4 crt45_K8 crt45_K16) := by
  refine Subtype.mk ?v ?h; case h => conv => rhs; reduce

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
def ryZFast_7Sub : Subtype (fun z : RYZoneFastCfg => z = mkRYZoneFastCfg ryPreSub.1 ryZoneCfg_7 ryPreSub.1.sgs_7 2 crt78_L crt78_K4 crt78_K8 crt78_K16) := by
  refine Subtype.mk ?v ?h; case h => conv => rhs; reduce

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
def ryZFast_8Sub : Subtype (fun z : RYZoneFastCfg => z = mkRYZoneFastCfg ryPreSub.1 ryZoneCfg_8 ryPreSub.1.sgs_8 2 crt78_L crt78_K4 crt78_K8 crt78_K16) := by
  refine Subtype.mk ?v ?h; case h => conv => rhs; reduce

def evalPhiBandStep (j num1 : Nat) (acc : Nat × Nat × Bool) (it : PhiBandItem) : Nat × Nat × Bool :=
  let (loB, hiB, okB) := evalBudBounds1 it.be j num1
  forceNat (Nat.add acc.1 (Nat.shiftLeft (Nat.mul loB it.cMask) it.localSh)) fun lv =>
  forceNat (Nat.add acc.2.1 (Nat.shiftLeft (Nat.mul hiB it.cMask) it.localSh)) fun hv =>
  (lv, hv, acc.2.2 && okB)

def sliceSlotBound64Fast (pb : PhiBandsFast) (kctx : KnotZoneCtx) (j num1 : Nat) (s : SuperState) : Bool :=
  let r0 := pb.band0.foldl (evalPhiBandStep j num1) (0, 0, true)
  let r1 := pb.band1.foldl (evalPhiBandStep j num1) (0, 0, true)
  let r2 := pb.band2.foldl (evalPhiBandStep j num1) (0, 0, true)
  let r3 := pb.band3.foldl (evalPhiBandStep j num1) (0, 0, true)
  let rw := pb.bandWide.foldl (evalPhiBandStep j num1) (0, 0, true)
  let okAll := r0.2.2 && r1.2.2 && r2.2.2 && r3.2.2 && rw.2.2
  Bool.rec
    false
    (forceNat (Nat.add (Nat.add r0.1 (Nat.shiftLeft r1.1 44032))
        (Nat.add (Nat.shiftLeft r2.1 88064) (Nat.add (Nat.shiftLeft r3.1 132096) rw.1))) fun lv =>
     forceNat (Nat.add (Nat.add r0.2.1 (Nat.shiftLeft r1.2.1 44032))
        (Nat.add (Nat.shiftLeft r2.2.1 88064) (Nat.add (Nat.shiftLeft r3.2.1 132096) rw.2.1))) fun hv =>
     simdLe64 kctx.h64_2754 lv (Nat.land s.lo kctx.copFullAll) &&
     simdLe64 kctx.h64_2754 (Nat.land s.hi kctx.copFullAll) hv)
    okAll

def checkNmItemWithFolds (ev : NmEval13) (lo1 hi1 lo5 hi5 : Nat) (p : NonMaxPre) : Bool :=
  let nm := p.nm
  let (loB, hiB, okB) := getNmEval nm.phi ev
  Bool.rec
    false
    (Bool.rec
      (Bool.rec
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
    okB

def evalNmFoldGroup (ev : NmEval13) (pComb : Bool) (lo1p hi1p lo5p hi5p : Nat) (fg : NmFoldGroup) : Bool :=
  forceNat (Bool.rec (fold64Fast fg.bits fg.mod64 fg.m lo1p) lo1p (Nat.beq fg.m 1)) fun lo1 =>
  forceNat (Bool.rec (fold64Fast fg.bits fg.mod64 fg.m hi1p) hi1p (Nat.beq fg.m 1)) fun hi1 =>
  Bool.rec
    (forceNat (Bool.rec (fold64Fast fg.bits fg.mod64 fg.m lo5p) lo5p (Nat.beq fg.m 1)) fun lo5 =>
     forceNat (Bool.rec (fold64Fast fg.bits fg.mod64 fg.m hi5p) hi5p (Nat.beq fg.m 1)) fun hi5 =>
     fg.items.all (checkNmItemWithFolds ev lo1 hi1 lo5 hi5))
    (fg.items.all (checkNmItemWithFolds ev lo1 hi1 0 0))
    pComb

def evalNmParentGroup (ev : NmEval13) (b16Lo top8Lo b16Hi top8Hi : Nat) (pg : NmParentGroup) : Bool :=
  forceNat (extractParentFast b16Lo top8Lo pg.bin1Is16 pg.sh1 pg.maskHp) fun lo1p =>
  forceNat (extractParentFast b16Hi top8Hi pg.bin1Is16 pg.sh1 pg.maskHp) fun hi1p =>
  Bool.rec
    (forceNat (extractParentFast b16Lo top8Lo pg.bin5Is16 pg.sh5 pg.maskHp) fun lo5p =>
     forceNat (extractParentFast b16Hi top8Hi pg.bin5Is16 pg.sh5 pg.maskHp) fun hi5p =>
     pg.folds.all (evalNmFoldGroup ev false lo1p hi1p lo5p hi5p))
    (pg.folds.all (evalNmFoldGroup ev true lo1p hi1p 0 0))
    pg.pComb

def checkKnot64Fast (zc : RYZoneFastCfg) (fc : RYFastCtx) (kctx : KnotZoneCtx) (j : Nat) (s : SuperState) : Bool :=
  forceNat (Nat.shiftLeft (Nat.add (Nat.mul (knot j) mDen) (mNumF j)) 28) fun num1 =>
  Bool.rec
    (let ev := evalNmBudsSmall zc.nmBuds j num1
     forceNat (Nat.shiftRight s.lo 82944) fun top8Lo =>
     forceNat (Nat.shiftRight top8Lo 82944) fun b16Lo =>
     forceNat (Nat.shiftRight s.hi 82944) fun top8Hi =>
     forceNat (Nat.shiftRight top8Hi 82944) fun b16Hi =>
     fc.nmSmallGroups.all (evalNmParentGroup ev b16Lo top8Lo b16Hi top8Hi))
    (Bool.rec
      false
      (let ev := evalNmBuds13 zc.nmBuds j num1
       forceNat (Nat.shiftRight s.lo 82944) fun top8Lo =>
       forceNat (Nat.shiftRight top8Lo 82944) fun b16Lo =>
       forceNat (Nat.shiftRight s.hi 82944) fun top8Hi =>
       forceNat (Nat.shiftRight top8Hi 82944) fun b16Hi =>
       fc.nmGroups.all (evalNmParentGroup ev b16Lo top8Lo b16Hi top8Hi))
      (sliceSlotBound64Fast zc.phiBands kctx j num1 s))
    (Nat.beq (Nat.mod (Nat.sub j zc.jBaseSup) zc.kSupBig) 0)

structure CrtRes where
  r16_0 : Nat
  r16_1 : Nat
  r16_2 : Nat
  r16_3 : Nat
  r16_4 : Nat
  r16_5 : Nat
  r16_6 : Nat
  r16_7 : Nat
  r16_8 : Nat
  r16_9 : Nat
  r16_10 : Nat
  r16_11 : Nat
  r16_12 : Nat
  r16_13 : Nat
  r16_14 : Nat
  r8_0 : Nat
  r8_1 : Nat
  r8_2 : Nat
  r8_3 : Nat
  r8_4 : Nat
  r8_5 : Nat
  r8_6 : Nat
  r4_0 : Nat
  r4_1 : Nat
  r4_2 : Nat
  r2_0 : Nat

def buildCrtRes (fc : RYFastCtx) (maxDLog L K4 K8 K16 p : Nat) : CrtRes :=
  forceNat (Nat.land p fc.m426k) fun pL =>
  forceNat (Nat.shiftRight p 425984) fun pR =>
  forceNat (Nat.land pL fc.m213k) fun p03 =>
  forceNat (Nat.shiftRight pL 212992) fun p47 =>
  forceNat (Nat.land pR fc.m213k) fun p8B =>
  if Nat.beq maxDLog 2 then
    forceNat (Nat.mod p03 L) fun r4_0 =>
    forceNat (Nat.mod p47 L) fun r4_1 =>
    forceNat (Nat.mod p8B L) fun r4_2 =>
    forceNat (Nat.mod (Nat.add r4_0 (Nat.mul K16 r4_1)) L) fun r2_0 =>
    ⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0, 0,0,0,0,0,0,0, r4_0, r4_1, r4_2, r2_0⟩
  else
    forceNat (Nat.shiftRight pR 212992) fun pCF =>
    forceNat (Nat.land p03 fc.m106k) fun q01 =>
    forceNat (Nat.shiftRight p03 106496) fun q23 =>
    forceNat (Nat.land p47 fc.m106k) fun q45 =>
    forceNat (Nat.shiftRight p47 106496) fun q67 =>
    forceNat (Nat.land p8B fc.m106k) fun q89 =>
    forceNat (Nat.shiftRight p8B 106496) fun qAB =>
    forceNat (Nat.land pCF fc.m106k) fun qCD =>
    if Nat.beq maxDLog 3 then
      forceNat (Nat.mod q01 L) fun r8_0 =>
      forceNat (Nat.mod q23 L) fun r8_1 =>
      forceNat (Nat.mod q45 L) fun r8_2 =>
      forceNat (Nat.mod q67 L) fun r8_3 =>
      forceNat (Nat.mod q89 L) fun r8_4 =>
      forceNat (Nat.mod qAB L) fun r8_5 =>
      forceNat (Nat.mod qCD L) fun r8_6 =>
      forceNat (Nat.mod (Nat.add r8_0 (Nat.mul K8 r8_1)) L) fun r4_0 =>
      forceNat (Nat.mod (Nat.add r8_2 (Nat.mul K8 r8_3)) L) fun r4_1 =>
      forceNat (Nat.mod (Nat.add r8_4 (Nat.mul K8 r8_5)) L) fun r4_2 =>
      forceNat (Nat.mod (Nat.add r4_0 (Nat.mul K16 r4_1)) L) fun r2_0 =>
      ⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0, r8_0, r8_1, r8_2, r8_3, r8_4, r8_5, r8_6, r4_0, r4_1, r4_2, r2_0⟩
    else
      forceNat (Nat.shiftRight pCF 106496) fun qEF =>
      forceNat (Nat.mod (Nat.land q01 fc.m53k) L) fun u0 =>
      forceNat (Nat.mod (Nat.shiftRight q01 53248) L) fun u1 =>
      forceNat (Nat.mod (Nat.land q23 fc.m53k) L) fun u2 =>
      forceNat (Nat.mod (Nat.shiftRight q23 53248) L) fun u3 =>
      forceNat (Nat.mod (Nat.land q45 fc.m53k) L) fun u4 =>
      forceNat (Nat.mod (Nat.shiftRight q45 53248) L) fun u5 =>
      forceNat (Nat.mod (Nat.land q67 fc.m53k) L) fun u6 =>
      forceNat (Nat.mod (Nat.shiftRight q67 53248) L) fun u7 =>
      forceNat (Nat.mod (Nat.land q89 fc.m53k) L) fun u8 =>
      forceNat (Nat.mod (Nat.shiftRight q89 53248) L) fun u9 =>
      forceNat (Nat.mod (Nat.land qAB fc.m53k) L) fun u10 =>
      forceNat (Nat.mod (Nat.shiftRight qAB 53248) L) fun u11 =>
      forceNat (Nat.mod (Nat.land qCD fc.m53k) L) fun u12 =>
      forceNat (Nat.mod (Nat.shiftRight qCD 53248) L) fun u13 =>
      forceNat (Nat.mod (Nat.land qEF fc.m53k) L) fun u14 =>
      forceNat (Nat.mod (Nat.add u0 (Nat.mul K4 u1)) L) fun r8_0 =>
      forceNat (Nat.mod (Nat.add u2 (Nat.mul K4 u3)) L) fun r8_1 =>
      forceNat (Nat.mod (Nat.add u4 (Nat.mul K4 u5)) L) fun r8_2 =>
      forceNat (Nat.mod (Nat.add u6 (Nat.mul K4 u7)) L) fun r8_3 =>
      forceNat (Nat.mod (Nat.add u8 (Nat.mul K4 u9)) L) fun r8_4 =>
      forceNat (Nat.mod (Nat.add u10 (Nat.mul K4 u11)) L) fun r8_5 =>
      forceNat (Nat.mod (Nat.add u12 (Nat.mul K4 u13)) L) fun r8_6 =>
      forceNat (Nat.mod (Nat.add r8_0 (Nat.mul K8 r8_1)) L) fun r4_0 =>
      forceNat (Nat.mod (Nat.add r8_2 (Nat.mul K8 r8_3)) L) fun r4_1 =>
      forceNat (Nat.mod (Nat.add r8_4 (Nat.mul K8 r8_5)) L) fun r4_2 =>
      forceNat (Nat.mod (Nat.add r4_0 (Nat.mul K16 r4_1)) L) fun r2_0 =>
      ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14,
       r8_0, r8_1, r8_2, r8_3, r8_4, r8_5, r8_6, r4_0, r4_1, r4_2, r2_0⟩

def crtGet (dLog t : Nat) (c : CrtRes) : Nat :=
  match dLog with
  | 4 =>
    match t with
    | 0 => c.r16_0 | 1 => c.r16_1 | 2 => c.r16_2 | 3 => c.r16_3
    | 4 => c.r16_4 | 5 => c.r16_5 | 6 => c.r16_6 | 7 => c.r16_7
    | 8 => c.r16_8 | 9 => c.r16_9 | 10 => c.r16_10 | 11 => c.r16_11
    | 12 => c.r16_12 | 13 => c.r16_13 | _ => c.r16_14
  | 3 =>
    match t with
    | 0 => c.r8_0 | 1 => c.r8_1 | 2 => c.r8_2 | 3 => c.r8_3
    | 4 => c.r8_4 | 5 => c.r8_5 | _ => c.r8_6
  | 2 =>
    match t with
    | 0 => c.r4_0 | 1 => c.r4_1 | _ => c.r4_2
  | _ => c.r2_0

structure SubPhi4 where
  b2 : Nat × Nat × Bool
  b4 : Nat × Nat × Bool
  b6 : Nat × Nat × Bool
  b8 : Nat × Nat × Bool

def getSubPhi (phi : Nat) (sp : SubPhi4) : Nat × Nat × Bool :=
  match phi with
  | 2 => sp.b2
  | 4 => sp.b4
  | 6 => sp.b6
  | _ => sp.b8

def mkSubBound (num28 den bSc : Nat) : Nat × Nat × Bool :=
  forceNat (Nat.div num28 den) fun cLo =>
  forceNat (Nat.sub (Nat.add cLo 1) bSc) fun loB =>
  forceNat (Nat.add cLo bSc) fun hiB =>
  (loB, hiB, Nat.blt hiB (Nat.shiftLeft 1 63))

def checkOneSubModFast (sp : SubPhi4) (lo1 hi1 lo5 hi5 : Nat) (sc : SubModCheck) : Bool :=
  let (loB, hiB, okB) := getSubPhi sc.phi sp
  let bits := Nat.mul 64 sc.Hq
  Bool.rec
    false
    (forceNat (fold64Fast bits sc.mod64 sc.m lo1) fun l1 =>
     forceNat (fold64Fast bits sc.mod64 sc.m hi1) fun h1 =>
     forceNat (fold64Fast bits sc.mod64 sc.m lo5) fun l5 =>
     forceNat (fold64Fast bits sc.mod64 sc.m hi5) fun h5 =>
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
    okB

structure SubAcc4 where
  lo1 : Nat
  hi1 : Nat
  lo5 : Nat
  hi5 : Nat

def initSubGroupAcc (b16Lo top8Lo b16Hi top8Hi : Nat) (gf : SubGroupFast) : SubGroupFast × SubAcc4 :=
  let g := gf.sg.g
  forceNat (extractParentFast b16Lo top8Lo gf.bin1Is16 gf.sh1 gf.sg.maskHp) fun rLo1 =>
  forceNat (extractParentFast b16Hi top8Hi gf.bin1Is16 gf.sh1 gf.sg.maskHp) fun rHi1 =>
  forceNat (extractParentFast b16Lo top8Lo gf.bin5Is16 gf.sh5 gf.sg.maskHp) fun rLo5 =>
  forceNat (extractParentFast b16Hi top8Hi gf.bin5Is16 gf.sh5 gf.sg.maskHp) fun rHi5 =>
  if Nat.beq g.mInit 1 then
    (gf, ⟨rLo1, rHi1, rLo5, rHi5⟩)
  else
    forceNat (fold64Fast gf.foldBits gf.foldMask g.mInit rLo1) fun lo1 =>
    forceNat (fold64Fast gf.foldBits gf.foldMask g.mInit rHi1) fun hi1 =>
    forceNat (fold64Fast gf.foldBits gf.foldMask g.mInit rLo5) fun lo5 =>
    forceNat (fold64Fast gf.foldBits gf.foldMask g.mInit rHi5) fun hi5 =>
    (gf, ⟨lo1, hi1, lo5, hi5⟩)

def stepSubGroupList (fc : RYFastCtx) (sp : SubPhi4) (k0 r1 r5 llo lhi : Nat) :
    List (SubGroupFast × SubAcc4) → Option (List (SubGroupFast × SubAcc4))
  | [] => some []
  | (gf, acc) :: rest =>
    let H := gf.sg.g.H
    let m13 := gf.sg.m13
    forceNat (Nat.mod r1 m13) fun u1 =>
    forceNat (Nat.mod r5 m13) fun u5 =>
    forceNat (Bool.rec (rotW13ZeroSkip H m13 u1 (Nat.mod k0 H)) u1 gf.shAlwaysZero) fun v1 =>
    forceNat (Bool.rec (rotW13ZeroSkip H m13 u5 (Nat.mod k0 H)) u5 gf.shAlwaysZero) fun v5 =>
    forceNat (expand13to64Dispatch fc H v1) fun c1 =>
    forceNat (expand13to64Dispatch fc H v5) fun c5 =>
    forceNat (Nat.add acc.lo1 (Nat.mul c1 llo)) fun lo1' =>
    forceNat (Nat.add acc.hi1 (Nat.mul c1 lhi)) fun hi1' =>
    forceNat (Nat.add acc.lo5 (Nat.mul c5 llo)) fun lo5' =>
    forceNat (Nat.add acc.hi5 (Nat.mul c5 lhi)) fun hi5' =>
    Bool.rec
      none
      (match stepSubGroupList fc sp k0 r1 r5 llo lhi rest with
       | none => none
       | some tl => some ((gf, ⟨lo1', hi1', lo5', hi5'⟩) :: tl))
      (gf.sg.checks.all (checkOneSubModFast sp lo1' hi1' lo5' hi5'))

def evalSubLevelLoop (fc : RYFastCtx) (lvl : SubLevelFast) (blk jBlk sShift9 sD2_c0 sD_c1 c2 bSc2 bSc4 bSc6 bSc8 : Nat)
    (res1 res5 : CrtRes) : Nat → Nat → List (SubGroupFast × SubAcc4) → Bool
  | 0, _, _ => true
  | fuel + 1, t, stList =>
    let k0 := Nat.add (Nat.mul blk 65536) (Nat.mul t lvl.step)
    let a := Nat.add (Nat.mul 6 k0) 1
    let b := Nat.add (Nat.mul 6 (Nat.sub (Nat.add k0 lvl.step) 1)) 5
    forceNat (ryLogLo a) fun llo =>
    forceNat (ryLogHi b) fun lhi =>
    let r1 := crtGet lvl.dLog t res1
    let r5 := crtGet lvl.dLog t res5
    let jj := Nat.add (Nat.mul lvl.sD jBlk) (Nat.add t 1)
    let u := Nat.sub jj (Nat.mul lvl.sD sShift9)
    let mNumS := Nat.add (Nat.add sD2_c0 (Nat.mul sD_c1 u)) (Nat.mul (Nat.mul c2 u) u)
    forceNat (Nat.shiftLeft (Nat.add (Nat.mul (knotSub lvl.sD jj) lvl.mDS) mNumS) 28) fun num28 =>
    let zBd : Nat × Nat × Bool := (0, 0, false)
    let bd2 := Bool.rec zBd (mkSubBound num28 (Nat.mul 2 lvl.mDS) bSc2) lvl.need2
    let bd4 := Bool.rec zBd (mkSubBound num28 (Nat.mul 4 lvl.mDS) bSc4) lvl.need4
    let bd6 := Bool.rec zBd (mkSubBound num28 (Nat.mul 6 lvl.mDS) bSc6) lvl.need6
    let bd8 := Bool.rec zBd (mkSubBound num28 (Nat.mul 8 lvl.mDS) bSc8) lvl.need8
    let sp : SubPhi4 := ⟨bd2, bd4, bd6, bd8⟩
    match stepSubGroupList fc sp k0 r1 r5 llo lhi stList with
    | none => false
    | some stList' =>
      evalSubLevelLoop fc lvl blk jBlk sShift9 sD2_c0 sD_c1 c2 bSc2 bSc4 bSc6 bSc8 res1 res5 fuel (Nat.add t 1) stList'

def evalSubLevelFast (fc : RYFastCtx) (blk jBlk sShift9 c0 c1 c2 bSc2 bSc4 bSc6 bSc8 b16Lo top8Lo b16Hi top8Hi : Nat)
    (res1 res5 : CrtRes) (lvl : SubLevelFast) : Bool :=
  let initList := lvl.groups.map (initSubGroupAcc b16Lo top8Lo b16Hi top8Hi)
  forceNat (Nat.mul (Nat.mul lvl.sD lvl.sD) c0) fun sD2_c0 =>
  forceNat (Nat.mul lvl.sD c1) fun sD_c1 =>
  evalSubLevelLoop fc lvl blk jBlk sShift9 sD2_c0 sD_c1 c2 bSc2 bSc4 bSc6 bSc8 res1 res5 (Nat.sub lvl.sD 1) 0 initList

def checkSubKnots64Fast (zc : RYZoneFastCfg) (fc : RYFastCtx) (blk : Nat) (s : SuperState) (p1 p5 : Nat) : Bool :=
  forceNat (Nat.shiftRight s.lo 165888) fun b16Lo =>
  forceNat (Nat.shiftRight s.hi 165888) fun b16Hi =>
  forceNat (Bool.rec (Nat.shiftRight s.lo 82944) 0 zc.bin16Only) fun top8Lo =>
  forceNat (Bool.rec (Nat.shiftRight s.hi 82944) 0 zc.bin16Only) fun top8Hi =>
  let res1 := buildCrtRes fc zc.maxDLog zc.crtL zc.crtK4 zc.crtK8 zc.crtK16 p1
  let res5 := buildCrtRes fc zc.maxDLog zc.crtL zc.crtK4 zc.crtK8 zc.crtK16 p5
  let jBlk := Nat.sub blk firstBlock
  let sSeg := mSegOfF jBlk
  forceNat (mSegC0F sSeg) fun c0 =>
  forceNat (mSegC1F sSeg) fun c1 =>
  forceNat (mSegC2F sSeg) fun c2 =>
  let sShift9 := Nat.shiftLeft sSeg 9
  forceNat (Nat.shiftLeft (evalBudVal zc.nmBuds.b2 jBlk) 28) fun bSc2 =>
  forceNat (Nat.shiftLeft (evalBudVal zc.nmBuds.b4 jBlk) 28) fun bSc4 =>
  forceNat (Nat.shiftLeft (evalBudVal zc.nmBuds.b6 jBlk) 28) fun bSc6 =>
  forceNat (Nat.shiftLeft (evalBudVal zc.nmBuds.b8 jBlk) 28) fun bSc8 =>
  zc.subLevels.all (evalSubLevelFast fc blk jBlk sShift9 c0 c1 c2 bSc2 bSc4 bSc6 bSc8 b16Lo top8Lo b16Hi top8Hi res1 res5)

def walkSuper64Fast {α : Sort u} (zc : RYZoneFastCfg) (fc : RYFastCtx) (pc : RYPreCtx) (sp16 : Nat → Nat) :
    Nat → Nat → Nat → Nat → SuperState → (SuperState → Bool → α) → α :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → SuperState → (SuperState → Bool → α) → α)
    (fun blk c1 c5 s k =>
      let kStart := Nat.mul blk 65536
      forceNat (Nat.xor pc.mBit16 (Nat.land c1 pc.mBit16)) fun s1 =>
      forceNat (Nat.xor pc.mBit16 (Nat.land c5 pc.mBit16)) fun s5 =>
      forceNat (sp16 s1) fun p1 =>
      forceNat (sp16 s5) fun p5 =>
      let subOk := Bool.rec true (checkSubKnots64Fast zc fc blk s p1 p5) (Nat.ble firstBlock blk)
      Bool.rec
        (k s false)
        (v4_accumSuperPFast pc.ectx fc.frt pc.kctx.maskTop5 kStart 65536 p1 p5 s fun s' okAcc =>
          Bool.rec
            (k s' false)
            (let nextBlk := Nat.add blk 1
             Bool.rec
               (k s' true)
               (Bool.rec (k s' false) (k s' true)
                 (checkKnot64Fast zc fc pc.kctx (Nat.sub nextBlk firstBlock) s'))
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

def runSuperZoneMultiFast {α : Sort u} (zc : RYZoneFastCfg) (fc : RYFastCtx) (pc : RYPreCtx)
    (sp16 : Nat → Nat) (pats : List (Nat × Nat × Nat × Nat)) :
    Nat → Nat → SuperState → (SuperState → Bool → α) → α :=
  Nat.rec (motive := fun _ => Nat → SuperState → (SuperState → Bool → α) → α)
    (fun _ s k => k s true)
    (fun _ ih blk s k =>
      markFourPat2Branch 2097152 (Nat.mul blk 65536) pats fun c10 c11 c12 c13 c50 c51 c52 c53 =>
      walkSuper64Fast zc fc pc sp16 5 blk c10 c50 s fun s1 ok1 =>
      Bool.rec (k s1 false)
        (walkSuper64Fast zc fc pc sp16 5 (Nat.add blk 32) c11 c51 s1 fun s2 ok2 =>
         Bool.rec (k s2 false)
           (walkSuper64Fast zc fc pc sp16 5 (Nat.add blk 64) c12 c52 s2 fun s3 ok3 =>
            Bool.rec (k s3 false)
              (walkSuper64Fast zc fc pc sp16 5 (Nat.add blk 96) c13 c53 s3 fun s4 ok4 =>
               Bool.rec (k s4 false) (brk (ih (Nat.add blk 128) s4 k)) ok4)
              ok3)
           ok2)
        ok1)

def checkSuperZoneNFast (zc : RYZoneFastCfg) (fc : RYFastCtx) (pc : RYPreCtx)
    (n baseBlk : Nat) (st dest : SuperState) : Bool :=
  let initOk := Bool.rec true (checkKnot64Fast zc fc pc.kctx (Nat.sub baseBlk firstBlock) st) (Nat.ble firstBlock baseBlk)
  Bool.rec
    false
    (let sp16 := spread16_noC4k pc.m16k pc.m4k1 pc.c512 pc.m512 pc.c64 pc.m64m pc.c8 pc.m8m pc.mask16
     withSeedsPat 2097152 seeds2160 fun pats =>
     runSuperZoneMultiFast zc fc pc sp16 pats n baseBlk st fun last ok =>
       ok && leSuper28 pc.kctx.h64_2754 pc.kctx.maskTop5 last dest)
    initOk

def checkSuperZoneTail80Fast (zc : RYZoneFastCfg) (fc : RYFastCtx) (pc : RYPreCtx)
    (st dest : SuperState) : Bool :=
  Bool.rec
    false
    (let sp16 := spread16_noC4k pc.m16k pc.m4k1 pc.c512 pc.m512 pc.c64 pc.m64m pc.c8 pc.m8m pc.mask16
     markOne2Branch 4194304 (Nat.mul 23168 65536) seeds2160 fun c10 c50 =>
     walkSuper64Fast zc fc pc sp16 6 23168 c10 c50 st fun s2 ok2 =>
     Bool.rec false
       (markOne2Branch 1048576 (Nat.mul 23232 65536) seeds2160 fun c11 c51 =>
        walkSuper64Fast zc fc pc sp16 4 23232 c11 c51 s2 fun last ok3 =>
          ok3 && leSuper28 pc.kctx.h64_2754 pc.kctx.maskTop5 last dest)
       ok2)
    (checkKnot64Fast zc fc pc.kctx (Nat.sub 23168 firstBlock) st)

end

end Conjectures.Goldbach.BmorPsiPerQSmall
