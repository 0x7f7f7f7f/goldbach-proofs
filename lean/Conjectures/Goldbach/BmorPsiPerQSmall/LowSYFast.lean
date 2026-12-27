import Conjectures.Goldbach.BmorPsiPerQSmall.LowSYSieve
namespace Conjectures.Goldbach.BmorPsiPerQSmall
noncomputable section
universe u
def mNumFast (j : Nat) : Nat := mNumF j
def mNumSubFast (sD jj : Nat) : Nat := mNumSubF sD jj
def bud2PFast (b0 s1 b1 s2 j : Nat) : Nat :=
  let v1 := Nat.add b0 (Nat.mul s1 j)
  let v2 := Nat.add b1 (Nat.mul s2 j)
  Bool.rec v2 v1 (Nat.ble v1 v2)
def fLogLoSmF (p : Nat) : Nat := fastLogLo p
def fLogLoKnF (p : Nat) : Nat := fastLogLoKnot p
def fLogHiKnF (p : Nat) : Nat := fastLogHiKnot p
def syDegFF (shiftK offset p : Nat) : Nat := syFastDeg shiftK offset p
def syLoCutFF (shiftK tO2 x : Nat) : Nat := syLoCutFast shiftK tO2 x
def syHiCutFF (shiftK tO x : Nat) : Nat := syHiCutFast shiftK tO x
def sySpecCopPairOk (sp : SYSpec) (r r2 : Nat) : Bool :=
  let c12 := Nat.add (codeOf sp.codeTbl r) (codeOf sp.codeTbl r2)
  Nat.blt c12 sp.K &&
  Nat.beq (foldIdx3D sp.m0 sp.m1 sp.m2 c12) (codeOf sp.idxTbl (Nat.mod (Nat.mul r r2) sp.q)) &&
  (Nat.beq r r2 || !Nat.beq (codeOf sp.idxTbl r) (codeOf sp.idxTbl r2))
def sySpecCopOneOk (sp : SYSpec) (cop : List Nat) (r : Nat) : Bool :=
  Nat.blt (codeOf sp.codeTbl r) sp.K &&
  Nat.beq (cBitOf sp.cBitTbl r) (Nat.mul sySlotW (codeOf sp.codeTbl r)) &&
  Nat.blt (codeOf sp.idxTbl r) sp.phi &&
  cop.all (sySpecCopPairOk sp r)
def sySpecOkFast (sp : SYSpec) : Bool :=
  let cop := (List.range sp.q).filter fun r => Nat.beq (Nat.gcd r sp.q) 1
  Nat.blt 0 sp.q && Nat.ble sp.q 105 &&
  Nat.beq sp.phi cop.length && Nat.blt 0 sp.phi &&
  Nat.blt 0 sp.m0 && Nat.blt 0 sp.m1 && Nat.blt 0 sp.m2 &&
  Nat.beq sp.phi (Nat.mul (Nat.mul sp.m0 sp.m1) sp.m2) &&
  Nat.beq sp.K (Nat.mul (Nat.mul (Nat.sub (Nat.mul 2 sp.m0) 1) (Nat.sub (Nat.mul 2 sp.m1) 1)) (Nat.sub (Nat.mul 2 sp.m2) 1)) &&
  Nat.beq (Nat.mod (Nat.mul 6 sp.qp) sp.q) 0 &&
  Nat.ble 3 sp.qp &&
  Nat.ble (Nat.mul 10 sp.qp) (Nat.mul sySlotW sp.K) &&
  (Nat.beq sp.sh5 0 || Nat.beq (Nat.mod (Nat.add (Nat.mul 6 sp.sh5) 1) sp.q) (Nat.mod 5 sp.q)) &&
  Nat.blt 0 sp.stepDiv && Nat.beq (Nat.mod knotStep sp.stepDiv) 0 &&
  Nat.ble 32 sp.shiftK && Nat.ble sp.shiftK 39 &&
  Nat.beq sp.offset (Nat.shiftRight (fastLogLo cutoff) sp.shiftK) &&
  ((Nat.beq sp.hiSh 5 && Nat.beq sp.shiftK 32 && Nat.ble sp.offset 524288 && Nat.ble (Nat.add sp.dMin (Nat.shiftLeft 1 sp.tailDepth)) 524288) ||
   (Nat.beq sp.hiSh 6 && Nat.beq sp.shiftK 33 && Nat.ble sp.offset 262144 && Nat.ble (Nat.add sp.dMin (Nat.shiftLeft 1 sp.tailDepth)) 262144) ||
   (Nat.beq sp.hiSh 7 && Nat.ble 34 sp.shiftK && Nat.ble sp.offset 131072 && Nat.ble (Nat.add sp.dMin (Nat.shiftLeft 1 sp.tailDepth)) 131072)) &&
  Nat.beq sp.h64Phi (simdH64 sp.phi) &&
  Nat.beq sp.u64Phi (slotSumPure 64 sp.phi (fun _ => 1)) &&
  cop.all (sySpecCopOneOk sp cop)
structure PolyPair where
  d : Nat
  p : Nat
def mrgPP (dB : Nat) (a b : PolyPair) : PolyPair :=
  Bool.rec
    (Bool.rec
      (Bool.rec
        (PolyPair.mk b.d (Nat.add b.p (Nat.shiftLeft a.p (Nat.mul dB (Nat.sub a.d b.d)))))
        (PolyPair.mk a.d (Nat.add a.p (Nat.shiftLeft b.p (Nat.mul dB (Nat.sub b.d a.d)))))
        (Nat.ble a.d b.d))
      a
      (Nat.beq b.p 0))
    b
    (Nat.beq a.p 0)
def pEx16F (q dB shiftK offset cBitTbl branch base bits : Nat) : PolyPair :=
  Bool.rec
    (let p0 := Nat.add (Nat.mul 6 base) branch
     let r0 := Nat.mod p0 q
     let origin := Nat.sub (syDegFF shiftK offset p0) 1
     let f (i : Nat) : Nat :=
       let p := Nat.add p0 (Nat.mul 6 i)
       let dg := syDegFF shiftK offset p
       let cBits := cBitOf cBitTbl (Nat.mod (Nat.add r0 (Nat.mul 6 i)) q)
       Nat.shiftLeft 1 (Nat.add (Nat.mul dB (Nat.sub dg origin)) cBits)
     PolyPair.mk origin (collect16 f 0 bits))
    (PolyPair.mk 0 0)
    (Nat.beq bits 0)
def pAx16F (q dB shiftK sMsk offset cBitTbl branch base bits : Nat) : PolyPair :=
  Bool.rec
    (let p0 := Nat.add (Nat.mul 6 base) branch
     let r0 := Nat.mod p0 q
     let anchor' := Nat.sub (fLogLoSmF p0) curvErr
     let origin := Nat.sub (Nat.shiftRight anchor' shiftK) offset
     let rem0 := Nat.land anchor' sMsk
     let slope6 := Nat.mul 6 (Nat.div logScale p0)
     let f (i : Nat) : Nat :=
       let dRel := Nat.shiftRight (Nat.add rem0 (Nat.mul slope6 i)) shiftK
       let cBits := cBitOf cBitTbl (Nat.mod (Nat.add r0 (Nat.mul 6 i)) q)
       Nat.shiftLeft 1 (Nat.add (Nat.mul dB dRel) cBits)
     PolyPair.mk origin (collect16 f 0 bits))
    (PolyPair.mk 0 0)
    (Nat.beq bits 0)
def p16x4F (leaf : Nat → Nat → PolyPair) (dB base w : Nat) : PolyPair :=
  Bool.rec
    (let r0 := leaf base (Nat.land w 65535)
     let r1 := leaf (Nat.add base 16) (Nat.land (Nat.shiftRight w 16) 65535)
     let r2 := leaf (Nat.add base 32) (Nat.land (Nat.shiftRight w 32) 65535)
     let r3 := leaf (Nat.add base 48) (Nat.shiftRight w 48)
     mrgPP dB (mrgPP dB r0 r1) (mrgPP dB r2 r3))
    (PolyPair.mk 0 0)
    (Nat.beq w 0)
def p64x4F (leaf : Nat → Nat → PolyPair) (dB base w : Nat) : PolyPair :=
  Bool.rec
    (let r0 := leaf base (Nat.land w 0xffffffffffffffff)
     let r1 := leaf (Nat.add base 64) (Nat.land (Nat.shiftRight w 64) 0xffffffffffffffff)
     let r2 := leaf (Nat.add base 128) (Nat.land (Nat.shiftRight w 128) 0xffffffffffffffff)
     let r3 := leaf (Nat.add base 192) (Nat.shiftRight w 192)
     mrgPP dB (mrgPP dB r0 r1) (mrgPP dB r2 r3))
    (PolyPair.mk 0 0)
    (Nat.beq w 0)
def pTileSmF (q dB shiftK sMsk offset cBitTbl branch base bits : Nat) : PolyPair :=
  Bool.rec
    (let p0 := Nat.add (Nat.mul 6 base) branch
     Bool.rec
       (p64x4F (p16x4F (pEx16F q dB shiftK offset cBitTbl branch) dB) dB base bits)
       (p64x4F (p16x4F (pAx16F q dB shiftK sMsk offset cBitTbl branch) dB) dB base bits)
       (Nat.ble 196608 p0))
    (PolyPair.mk 0 0)
    (Nat.beq bits 0)
def bPolySmF (q dB shiftK sMsk offset cBitTbl branch : Nat) :
    Nat → Nat → Nat → PolyPair :=
  Nat.rec (motive := fun _ => Nat → Nat → PolyPair)
    (fun base w => pTileSmF q dB shiftK sMsk offset cBitTbl branch base w)
    (fun d ih base w =>
      Bool.rec
        (let half := Nat.shiftLeft 1 (Nat.add 8 d)
         let lo := Nat.land w (Nat.sub (Nat.shiftLeft 1 half) 1)
         let hi := Nat.shiftRight w half
         mrgPP dB (ih base lo) (ih (Nat.add base half) hi))
        (PolyPair.mk 0 0)
        (Nat.beq w 0))
def foldModSkip10 (qp lQ10 slLen slSp : Nat) : Nat :=
  Bool.rec (Nat.mod slSp lQ10) slSp (Nat.blt slLen qp)
def rotW10ZeroSkip (qp lQ10 u sh : Nat) : Nat :=
  Bool.rec (rotW 10 qp lQ10 u sh) u (Nat.beq sh 0)
def slLoop10F (qp lQ10 dB stride baseOff rem0 slope6 len : Nat) :
    Nat → Nat → Nat → Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Nat)
    (fun _ _ _ acc => acc)
    (fun _ ih iCur dCur spRem acc =>
      Bool.rec
        (let target := Nat.mul (Nat.add dCur 1) stride
         let rawCut := Nat.div (Nat.add (Nat.sub target rem0) (Nat.sub slope6 1)) slope6
         let nextCut := Bool.rec len rawCut (Nat.ble rawCut len)
         let slLen := Nat.sub nextCut iCur
         let slBits10 := Nat.mul 10 slLen
         let slSp := Nat.land spRem (Nat.sub (Nat.shiftLeft 1 slBits10) 1)
         let spNext := Nat.shiftRight spRem slBits10
         let acc' :=
           Bool.rec
             (let folded := foldModSkip10 qp lQ10 slLen slSp
              let rot := rotW10ZeroSkip qp lQ10 folded (Nat.mod (Nat.add baseOff iCur) qp)
              Nat.add acc (Nat.shiftLeft rot (Nat.mul dB dCur)))
             acc
             (Nat.beq slSp 0)
         ih nextCut (Nat.add dCur 1) spNext acc')
        acc
        (Nat.ble len iCur || Nat.beq spRem 0))
inductive OctTree where
  | zero
  | leaf (base anchor slope6 sp : Nat)
  | node (l r : OctTree)
def mkOctL (spFn : Nat → Nat) (branch base bits : Nat) : OctTree :=
  Bool.rec
    (let p0 := Nat.add (Nat.mul 6 base) branch
     let anchor := Nat.sub (fLogLoSmF p0) curvErr
     let slope6 := Nat.mul 6 (Nat.div logScale p0)
     let sp := spFn bits
     OctTree.leaf base anchor slope6 sp)
    OctTree.zero
    (Nat.beq bits 0)
def mkOctT (spFn : Nat → Nat) (tileLog branch : Nat) : Nat → Nat → Nat → OctTree :=
  Nat.rec (motive := fun _ => Nat → Nat → OctTree)
    (fun base w => mkOctL spFn branch base w)
    (fun d ih base w =>
      Bool.rec
        (let half := Nat.shiftLeft 1 (Nat.add tileLog d)
         let lo := Nat.land w (Nat.sub (Nat.shiftLeft 1 half) 1)
         let hi := Nat.shiftRight w half
         OctTree.node (ih base lo) (ih (Nat.add base half) hi))
        OctTree.zero
        (Nat.beq w 0))
def evPreOct (tileLen qp lQ10 dB shiftK stride sMsk offset rotOff : Nat) :
    OctTree → PolyPair
  | .zero => PolyPair.mk 0 0
  | .leaf base anchor slope6 sp =>
    let origin := Nat.sub (Nat.shiftRight anchor shiftK) offset
    let rem0 := Nat.land anchor sMsk
    let maxD := Nat.add (Nat.shiftRight (Nat.add rem0 (Nat.mul slope6 tileLen)) shiftK) 1
    PolyPair.mk origin
      (slLoop10F qp lQ10 dB stride (Nat.add base rotOff) rem0 slope6 tileLen maxD 0 0 sp 0)
  | .node l r =>
    mrgPP dB
      (evPreOct tileLen qp lQ10 dB shiftK stride sMsk offset rotOff l)
      (evPreOct tileLen qp lQ10 dB shiftK stride sMsk offset rotOff r)
def evOctPreF (tileLen : Nat) (sp : SYSpec) (dB stride sMsk lQ10 mask10 : Nat)
    (t1 t5 : OctTree) : PolyPair :=
  Bool.rec
    (let r1 := evPreOct tileLen sp.qp lQ10 dB sp.shiftK stride sMsk sp.offset 0 t1
     let r5 := evPreOct tileLen sp.qp lQ10 dB sp.shiftK stride sMsk sp.offset sp.sh5 t5
     let rM := mrgPP dB r1 r5
     PolyPair.mk rM.d (scatterBranchGo sp.q dB sp.cBitTbl 1 mask10 rM.p sp.qp 0))
    (let r1 := evPreOct tileLen sp.qp lQ10 dB sp.shiftK stride sMsk sp.offset 0 t1
     let s1 := scatterBranchGo sp.q dB sp.cBitTbl 1 mask10 r1.p sp.qp 0
     let r5 := evPreOct tileLen sp.qp lQ10 dB sp.shiftK stride sMsk sp.offset 0 t5
     let s5 := scatterBranchGo sp.q dB sp.cBitTbl 5 mask10 r5.p sp.qp 0
     mrgPP dB (PolyPair.mk r1.d s1) (PolyPair.mk r5.d s5))
    (Nat.beq sp.sh5 0)
structure SYPreOcts where
  w10 : Nat
  w50 : Nat
  t1_1 : OctTree
  t1_5 : OctTree
  t2_1 : OctTree
  t2_5 : OctTree
  t3_1 : OctTree
  t3_5 : OctTree
  t4_1 : OctTree
  t4_5 : OctTree
  t5_1 : OctTree
  t5_5 : OctTree
  t6_1 : OctTree
  t6_5 : OctTree
def mkPreO (w10 w11 w12 w50 w51 w52 : Nat) : SYPreOcts :=
  let m16k := Nat.sub (Nat.shiftLeft 1 16384) 1
  let m32k := Nat.sub (Nat.shiftLeft 1 32768) 1
  let m64k := Nat.sub (Nat.shiftLeft 1 65536) 1
  let b1_1 := Nat.land (Nat.shiftRight w10 16384) m16k
  let b2_1 := Nat.land (Nat.shiftRight w10 32768) m32k
  let b3_1 := Nat.land (Nat.shiftRight w10 65536) m64k
  let b4_1 := Nat.shiftRight w10 131072
  let b1_5 := Nat.land (Nat.shiftRight w50 16384) m16k
  let b2_5 := Nat.land (Nat.shiftRight w50 32768) m32k
  let b3_5 := Nat.land (Nat.shiftRight w50 65536) m64k
  let b4_5 := Nat.shiftRight w50 131072
  SYPreOcts.mk
    w10 w50
    (mkOctT spread10_64 6 1 8 16384 b1_1)
    (mkOctT spread10_64 6 5 8 16384 b1_5)
    (mkOctT v4_spread10_128 7 1 8 32768 b2_1)
    (mkOctT v4_spread10_128 7 5 8 32768 b2_5)
    (mkOctT spread10_256 8 1 8 65536 b3_1)
    (mkOctT spread10_256 8 5 8 65536 b3_5)
    (mkOctT v4_spread10_512 9 1 8 131072 b4_1)
    (mkOctT v4_spread10_512 9 5 8 131072 b4_5)
    (mkOctT v4_spread10_1024 10 1 8 262144 w11)
    (mkOctT v4_spread10_1024 10 5 8 262144 w51)
    (mkOctT v4_spread10_2048 11 1 7 524288 w12)
    (mkOctT v4_spread10_2048 11 5 7 524288 w52)
structure Bands7 where
  b0 : PolyPair
  b1 : PolyPair
  b2 : PolyPair
  b3 : PolyPair
  b4 : PolyPair
  b5 : PolyPair
  b6 : PolyPair
def bB012F (pre : SYPreOcts) (sp : SYSpec) (dB stride sMsk lQ10 maskOct : Nat) :
    PolyPair × PolyPair × PolyPair :=
  let m16k := Nat.sub (Nat.shiftLeft 1 16384) 1
  let m32k := Nat.sub (Nat.shiftLeft 1 32768) 1
  let m64k := Nat.sub (Nat.shiftLeft 1 65536) 1
  Bool.rec
    (Bool.rec
      (let b0_1 := Nat.land pre.w10 m16k
       let b0_5 := Nat.land pre.w50 m16k
       let p01 := bPolySmF sp.q dB sp.shiftK sMsk sp.offset sp.cBitTbl 1 6 0 b0_1
       let p05 := bPolySmF sp.q dB sp.shiftK sMsk sp.offset sp.cBitTbl 5 6 0 b0_5
       let b0 := mrgPP dB p01 p05
       let b1 := evOctPreF 64 sp dB stride sMsk lQ10 maskOct pre.t1_1 pre.t1_5
       let b2 := evOctPreF 128 sp dB stride sMsk lQ10 maskOct pre.t2_1 pre.t2_5
       (b0, b1, b2))
      (let w1_32 := Nat.land pre.w10 m32k
       let w5_32 := Nat.land pre.w50 m32k
       let lo1_16 := Nat.land w1_32 m16k
       let hi1_16 := Nat.shiftRight w1_32 16384
       let lo5_16 := Nat.land w5_32 m16k
       let hi5_16 := Nat.shiftRight w5_32 16384
       let p01 := bPolySmF sp.q dB sp.shiftK sMsk sp.offset sp.cBitTbl 1 6 0 lo1_16
       let p05 := bPolySmF sp.q dB sp.shiftK sMsk sp.offset sp.cBitTbl 5 6 0 lo5_16
       let p11 := bPolySmF sp.q dB sp.shiftK sMsk sp.offset sp.cBitTbl 1 6 16384 hi1_16
       let p15 := bPolySmF sp.q dB sp.shiftK sMsk sp.offset sp.cBitTbl 5 6 16384 hi5_16
       let b0 := mrgPP dB p01 p05
       let b1 := mrgPP dB p11 p15
       let b2 := evOctPreF 128 sp dB stride sMsk lQ10 maskOct pre.t2_1 pre.t2_5
       (b0, b1, b2))
      (Nat.beq sp.shiftK 33))
    (let w1_64 := Nat.land pre.w10 m64k
     let w5_64 := Nat.land pre.w50 m64k
     let lo1_32 := Nat.land w1_64 m32k
     let hi1_32 := Nat.shiftRight w1_64 32768
     let lo5_32 := Nat.land w5_64 m32k
     let hi5_32 := Nat.shiftRight w5_64 32768
     let lo1_16 := Nat.land lo1_32 m16k
     let hi1_16 := Nat.shiftRight lo1_32 16384
     let lo5_16 := Nat.land lo5_32 m16k
     let hi5_16 := Nat.shiftRight lo5_32 16384
     let p01 := bPolySmF sp.q dB sp.shiftK sMsk sp.offset sp.cBitTbl 1 6 0 lo1_16
     let p05 := bPolySmF sp.q dB sp.shiftK sMsk sp.offset sp.cBitTbl 5 6 0 lo5_16
     let p11 := bPolySmF sp.q dB sp.shiftK sMsk sp.offset sp.cBitTbl 1 6 16384 hi1_16
     let p15 := bPolySmF sp.q dB sp.shiftK sMsk sp.offset sp.cBitTbl 5 6 16384 hi5_16
     let p21 := bPolySmF sp.q dB sp.shiftK sMsk sp.offset sp.cBitTbl 1 7 32768 hi1_32
     let p25 := bPolySmF sp.q dB sp.shiftK sMsk sp.offset sp.cBitTbl 5 7 32768 hi5_32
     (mrgPP dB p01 p05, mrgPP dB p11 p15, mrgPP dB p21 p25))
    (Nat.beq sp.shiftK 32)
def bB7F (pre : SYPreOcts) (sp : SYSpec) (dB stride sMsk lQ10 maskOct maskHi : Nat) : Bands7 :=
  let b012 := bB012F pre sp dB stride sMsk lQ10 maskOct
  let b3 := evOctPreF 256 sp dB stride sMsk lQ10 maskOct pre.t3_1 pre.t3_5
  let b4 := evOctPreF 512 sp dB stride sMsk lQ10 maskOct pre.t4_1 pre.t4_5
  let b5 := evOctPreF 1024 sp dB stride sMsk lQ10 maskOct pre.t5_1 pre.t5_5
  let b6 := evOctPreF 2048 sp dB stride sMsk lQ10 maskHi pre.t6_1 pre.t6_5
  Bands7.mk b012.1 b012.2.1 b012.2.2 b3 b4 b5 b6
def bandGe (d1 : Nat) (b : PolyPair) : Bool :=
  Nat.beq b.p 0 || Nat.ble d1 b.d
def hiBandsGe (dCut : Nat) (bs : Bands7) : Bool :=
  Nat.ble dCut (Nat.mul 2 bs.b1.d) &&
  bandGe bs.b1.d bs.b1 && bandGe bs.b1.d bs.b2 && bandGe bs.b1.d bs.b3 &&
  bandGe bs.b1.d bs.b4 && bandGe bs.b1.d bs.b5 && bandGe bs.b1.d bs.b6
def crossTerm (dB dCut l0 : Nat) (b : PolyPair) : Nat :=
  Bool.rec
    (let remBits := Nat.mul dB (Nat.sub dCut b.d)
     let l0r := Nat.land l0 (Nat.sub (Nat.shiftLeft 1 remBits) 1)
     Nat.shiftLeft (Nat.mul b.p l0r) (Nat.add (Nat.mul dB b.d) 1))
    0
    (Nat.beq b.p 0 || Nat.ble dCut b.d)
def crossSq7 (dB dCut : Nat) (bs : Bands7) : Nat :=
  let cutBits := Nat.mul dB dCut
  let l0 := Nat.shiftLeft bs.b0.p (Nat.mul dB bs.b0.d)
  let sq0 := Nat.land (Nat.mul l0 l0) (Nat.sub (Nat.shiftLeft 1 cutBits) 1)
  let c1 := crossTerm dB dCut l0 bs.b1
  let c2 := crossTerm dB dCut l0 bs.b2
  let c3 := crossTerm dB dCut l0 bs.b3
  let c4 := crossTerm dB dCut l0 bs.b4
  let c5 := crossTerm dB dCut l0 bs.b5
  let c6 := crossTerm dB dCut l0 bs.b6
  Nat.add (Nat.add (Nat.add sq0 c1) (Nat.add c2 c3)) (Nat.add (Nat.add c4 c5) c6)
structure AdvRes where
  j : Nat
  cut : Nat
  ok : Bool
def advLoGF (h64Phi u64Phi maxJ : Nat) (nextFn cutFn needFn : Nat → Nat)
    (curD rawLo : Nat) : Nat → Nat → Nat → AdvRes :=
  Nat.rec (motive := fun _ => Nat → Nat → AdvRes)
    (fun j maxNeed =>
      let c := cutFn j
      let ok := Nat.blt maxNeed (Nat.shiftLeft 1 63) && simdLe64 h64Phi (Nat.mul maxNeed u64Phi) rawLo
      AdvRes.mk j c ok)
    (fun _ ih j maxNeed =>
      let maxNeed' := maxFast maxNeed (needFn j)
      let j1 := nextFn j
      Bool.rec
        (let ok := Nat.blt maxNeed' (Nat.shiftLeft 1 63) && simdLe64 h64Phi (Nat.mul maxNeed' u64Phi) rawLo
         AdvRes.mk j1 0 ok)
        (let cut1 := cutFn j1
         Bool.rec
           (let ok := Nat.blt maxNeed' (Nat.shiftLeft 1 63) && simdLe64 h64Phi (Nat.mul maxNeed' u64Phi) rawLo
            AdvRes.mk j1 cut1 ok)
           (ih j1 maxNeed')
           (Nat.beq cut1 curD))
        (Nat.ble j1 maxJ))
def advHiGF (h64Phi u64Phi maxJ : Nat) (nextFn cutFn allowFn : Nat → Nat)
    (curD rawHi : Nat) : Nat → Nat → Nat → Bool → AdvRes :=
  Nat.rec (motive := fun _ => Nat → Nat → Bool → AdvRes)
    (fun j minAllow all63 =>
      let c := cutFn j
      let ok := all63 && simdLe64 h64Phi rawHi (Nat.mul minAllow u64Phi)
      AdvRes.mk j c ok)
    (fun _ ih j minAllow all63 =>
      let alw := allowFn j
      let all63' := all63 && Nat.blt alw (Nat.shiftLeft 1 63)
      let minAllow' := minFast minAllow alw
      let j1 := nextFn j
      Bool.rec
        (let ok := all63' && simdLe64 h64Phi rawHi (Nat.mul minAllow' u64Phi)
         AdvRes.mk j1 0 ok)
        (let cut1 := cutFn j1
         Bool.rec
           (let ok := all63' && simdLe64 h64Phi rawHi (Nat.mul minAllow' u64Phi)
            AdvRes.mk j1 cut1 ok)
           (ih j1 minAllow' all63')
           (Nat.beq cut1 curD))
        (Nat.ble j1 maxJ))
def bud4AtFast (b4 : SYBud4) (j : Nat) : Nat :=
  Bool.rec
    (Bool.rec
      (Bool.rec
        (bud2PFast b4.b30 b4.s31 b4.b31 b4.s32 (Nat.sub j 12578))
        (Bool.rec
          (bud2PFast b4.b20 b4.s21 b4.b21 b4.s22 (Nat.sub j 9122))
          (minFast (bud2PFast b4.b20 b4.s21 b4.b21 b4.s22 3456) (bud2PFast b4.b30 b4.s31 b4.b31 b4.s32 0))
          (Nat.beq j 12578))
        (Nat.ble j 12578))
      (Bool.rec
        (bud2PFast b4.b10 b4.s11 b4.b11 b4.s12 (Nat.sub j 3362))
        (minFast (bud2PFast b4.b10 b4.s11 b4.b11 b4.s12 5760) (bud2PFast b4.b20 b4.s21 b4.b21 b4.s22 0))
        (Nat.beq j 9122))
      (Nat.ble j 9122))
    (Bool.rec
      (bud2PFast b4.b00 b4.s01 b4.b01 b4.s02 j)
      (minFast (bud2PFast b4.b00 b4.s01 b4.b01 b4.s02 3362) (bud2PFast b4.b10 b4.s11 b4.b11 b4.s12 0))
      (Nat.beq j 3362))
    (Nat.ble j 3362)
def loNeedB4F (b4 : SYBud4) (den shLo j : Nat) : Nat :=
  let mN := mNumFast j
  let bud := Nat.mul (bud4AtFast b4 j) den
  Bool.rec (Nat.div (Nat.add (Nat.shiftLeft (Nat.sub mN bud) shLo) (Nat.sub den 1)) den) 0 (Nat.ble mN bud)
def hiAlwB4F (b4 : SYBud4) (den shHi j : Nat) : Nat :=
  let mN := mNumFast j
  let rhs := Nat.add mN (Nat.mul (bud4AtFast b4 j) den)
  Nat.div (Nat.shiftLeft rhs shHi) den
def loNeedWF (w : SYWinSpec) (den shLo jj : Nat) : Nat :=
  let mN := mNumSubFast w.sD jj
  let uJ := Nat.sub (Nat.div jj w.sD) w.jBaseS
  let bud := Nat.mul (bud2PFast w.b0 w.s1 w.b1 w.s2 uJ) den
  Bool.rec (Nat.div (Nat.add (Nat.shiftLeft (Nat.sub mN bud) shLo) (Nat.sub den 1)) den) 0 (Nat.ble mN bud)
def hiAlwWF (w : SYWinSpec) (den shHi jj : Nat) : Nat :=
  let mN := mNumSubFast w.sD jj
  let uJ := Nat.sub (Nat.div jj w.sD) w.jBaseS
  let rhs := Nat.add mN (Nat.mul (bud2PFast w.b0 w.s1 w.b1 w.s2 uJ) den)
  Nat.div (Nat.shiftLeft rhs shHi) den
structure ScanSt where
  cntV : Nat
  degV : Nat
  jLo : Nat
  loCut : Nat
  jHi : Nat
  hiCut : Nat
  ok : Bool
def scanLeafF (sp : SYSpec) (pw maxJ tO : Nat)
    (advLo : Nat → Nat → Nat → AdvRes) (advHi : Nat → Nat → Nat → AdvRes)
    (curD slice : Nat) (st : ScanSt) : ScanSt :=
  let cntV' := Bool.rec (Nat.add st.cntV slice) st.cntV (Nat.beq slice 0)
  let degV' := Bool.rec (Nat.add st.degV (Nat.mul slice curD)) st.degV (Nat.beq slice 0)
  let needLo := Nat.ble st.jLo maxJ && Nat.beq st.loCut curD
  let needHi := Nat.ble st.jHi maxJ && Nat.beq st.hiCut curD
  Bool.rec
    (ScanSt.mk cntV' degV' st.jLo st.loCut st.jHi st.hiCut true)
    (let cF := fold3D64 sp.m0 sp.m1 sp.m2 cntV'
     let dF := fold3D64 sp.m0 sp.m1 sp.m2 degV'
     let rawLo := Nat.add (Nat.mul tO cF) dF
     Bool.rec
       (let rawHi := Nat.add (Nat.shiftLeft rawLo sp.hiSh) (Nat.mul pw cF)
        let rHi := advHi curD rawHi st.jHi
        ScanSt.mk cntV' degV' st.jLo st.loCut rHi.j rHi.cut rHi.ok)
       (let rLo := advLo curD rawLo st.jLo
        Bool.rec
          (ScanSt.mk cntV' degV' rLo.j rLo.cut st.jHi st.hiCut false)
          (Bool.rec
            (ScanSt.mk cntV' degV' rLo.j rLo.cut st.jHi st.hiCut true)
            (let rawHi := Nat.add (Nat.shiftLeft rawLo sp.hiSh) (Nat.mul pw cF)
             let rHi := advHi curD rawHi st.jHi
             ScanSt.mk cntV' degV' rLo.j rLo.cut rHi.j rHi.cut rHi.ok)
            needHi)
          rLo.ok)
       needLo)
    (needLo || needHi)
def scanGridF (sp : SYSpec) (pw dB maxJ tO dCut : Nat)
    (advLo : Nat → Nat → Nat → AdvRes) (advHi : Nat → Nat → Nat → AdvRes) :
    Nat → Nat → Nat → ScanSt → ScanSt :=
  Nat.rec (motive := fun _ => Nat → Nat → ScanSt → ScanSt)
    (fun curD slice st => scanLeafF sp pw maxJ tO advLo advHi curD slice st)
    (fun d ih curD chunk st =>
      let half := Nat.shiftLeft 1 d
      Bool.rec
        (let s1 := ih curD chunk st
         Bool.rec
           (ScanSt.mk s1.cntV s1.degV s1.jLo s1.loCut s1.jHi s1.hiCut false)
           (Bool.rec
             (ScanSt.mk s1.cntV s1.degV s1.jLo s1.loCut s1.jHi s1.hiCut false)
             (ScanSt.mk s1.cntV s1.degV s1.jLo s1.loCut s1.jHi s1.hiCut true)
             (Nat.blt maxJ s1.jLo && Nat.blt maxJ s1.jHi))
           s1.ok)
        (let hBits := Nat.mul dB half
         let loChunk := Nat.land chunk (Nat.sub (Nat.shiftLeft 1 hBits) 1)
         let hiChunk := Nat.shiftRight chunk hBits
         let s1 := ih curD loChunk st
         Bool.rec
           (ScanSt.mk s1.cntV s1.degV s1.jLo s1.loCut s1.jHi s1.hiCut false)
           (Bool.rec
             (ih (Nat.add curD half) hiChunk s1)
             (ScanSt.mk s1.cntV s1.degV s1.jLo s1.loCut s1.jHi s1.hiCut true)
             (Nat.blt maxJ s1.jLo && Nat.blt maxJ s1.jHi))
           s1.ok)
        (Nat.blt (Nat.add curD half) dCut))
def dCB4 (sp : SYSpec) : Nat :=
  let tO := Nat.mul 2 sp.offset
  let tO2 := Nat.add tO 2
  let xEnd := knot knotCount
  Nat.add (maxFast (syLoCutFF sp.shiftK tO2 xEnd) (syHiCutFF sp.shiftK tO xEnd)) 1
def dCW (sp : SYSpec) (w : SYWinSpec) : Nat :=
  let tO := Nat.mul 2 sp.offset
  let tO2 := Nat.add tO 2
  let stepX := Nat.div knotStep w.sD
  let xEnd := Nat.add firstKnot (Nat.mul stepX w.jjEnd)
  Nat.add (maxFast (syLoCutFF sp.shiftK tO2 xEnd) (syHiCutFF sp.shiftK tO xEnd)) 1
def maxDCutWins (sp : SYSpec) : List SYWinSpec → Nat
  | [] => 0
  | w :: ws => maxFast (dCW sp w) (maxDCutWins sp ws)
def chkB4PF (pre : SYPreOcts) (sp : SYSpec) (b4 : SYBud4) : Bool :=
  Bool.rec
    false
    (let dB := Nat.mul sySlotW sp.K
     let stride := Nat.shiftLeft 1 sp.shiftK
     let sMsk := Nat.sub stride 1
     let lQ10 := Nat.sub (Nat.shiftLeft 1 (Nat.mul 10 sp.qp)) 1
     let maskOct := repK (Nat.sub 48 sp.shiftK) 1023 dB
     let maskHi := repK (Nat.sub 47 sp.shiftK) 1023 dB
     let pw := syPw sp.shiftK sp.hiSh
     let dCut := dCB4 sp
     Bool.rec
       false
       (let bs := bB7F pre sp dB stride sMsk lQ10 maskOct maskHi
        Bool.rec
          false
          (let sqTrunc := crossSq7 dB dCut bs
           let modB := Nat.sub (Nat.shiftLeft 1 dB) 1
           let modB2 := Nat.mul modB modB
           let frBits := Nat.mul dB sp.dMin
           let acBits := Nat.mul dB (Nat.sub dCut sp.dMin)
           let rem := Nat.mod (Nat.land sqTrunc (Nat.sub (Nat.shiftLeft 1 frBits) 1)) modB2
           let cnt0 := Nat.mod rem modB
           let deg0 := Nat.div rem modB
           let tail := Nat.land (Nat.shiftRight sqTrunc frBits) (Nat.sub (Nat.shiftLeft 1 acBits) 1)
           let den := Nat.mul sp.phi mDen
           let shLo := Nat.sub 49 sp.shiftK
           let shHi := Nat.sub (Nat.add 49 sp.hiSh) sp.shiftK
           let tO := Nat.mul 2 sp.offset
           let tO2 := Nat.add tO 2
           let lo0 := syLoCutFF sp.shiftK tO2 firstKnot
           let hi0 := syHiCutFF sp.shiftK tO firstKnot
           let advLo (curD rawLo jLo : Nat) : AdvRes :=
             advLoGF sp.h64Phi sp.u64Phi knotCount nextGrid124
               (fun j => syLoCutFF sp.shiftK tO2 (knot j))
               (loNeedB4F b4 den shLo) curD rawLo 256 jLo 0
           let advHi (curD rawHi jHi : Nat) : AdvRes :=
             advHiGF sp.h64Phi sp.u64Phi knotCount nextGrid124
               (fun j => syHiCutFF sp.shiftK tO (knot j))
               (hiAlwB4F b4 den shHi) curD rawHi 256 jHi (Nat.shiftLeft 1 63) true
           let res := scanGridF sp pw dB knotCount tO dCut advLo advHi
             sp.tailDepth sp.dMin tail (ScanSt.mk cnt0 deg0 0 lo0 0 hi0 true)
           res.ok && Nat.beq res.jLo 18163 && Nat.beq res.jHi 18163)
          (hiBandsGe dCut bs))
       (Nat.blt sp.dMin dCut && Nat.ble dCut (Nat.add sp.dMin (Nat.shiftLeft 1 sp.tailDepth))))
    (Nat.blt 0 sp.K && Nat.blt 0 sp.qp)
def incRemF (dB modB modB2 sqTrunc dPrev remPrev dCur : Nat) : Nat :=
  let b0 := Nat.mul dB dPrev
  let delta := Nat.mul dB (Nat.sub dCur dPrev)
  let mid := Nat.land (Nat.shiftRight sqTrunc b0) (Nat.sub (Nat.shiftLeft 1 delta) 1)
  let midMod := Nat.mod mid modB2
  Bool.rec
    (let factor := Nat.mod (Nat.add 1 (Nat.mul dPrev modB)) modB2
     Nat.mod (Nat.add remPrev (Nat.mul factor midMod)) modB2)
    midMod
    (Nat.beq dPrev 0)
def chkWinPF (sp : SYSpec) (dB pw modB modB2 sqTrunc rem : Nat) (w : SYWinSpec) (dCutW : Nat) : Bool :=
  let cnt0 := Nat.mod rem modB
  let deg0 := Nat.div rem modB
  let frBits := Nat.mul dB w.dStart
  let acBits := Nat.mul dB (Nat.sub dCutW w.dStart)
  let tail := Nat.land (Nat.shiftRight sqTrunc frBits) (Nat.sub (Nat.shiftLeft 1 acBits) 1)
  let den := Nat.mul (Nat.mul (Nat.mul sp.phi w.sD) w.sD) mDen
  let shLo := Nat.sub 49 sp.shiftK
  let shHi := Nat.sub (Nat.add 49 sp.hiSh) sp.shiftK
  let stepX := Nat.div knotStep w.sD
  let tO := Nat.mul 2 sp.offset
  let tO2 := Nat.add tO 2
  let lo0 := syLoCutFF sp.shiftK tO2 (Nat.add firstKnot (Nat.mul stepX w.jjStart))
  let hi0 := syHiCutFF sp.shiftK tO (Nat.add firstKnot (Nat.mul stepX w.jjStart))
  let expectedEnd := Nat.add w.jjEnd w.kSup
  let advLo (curD rawLo jLo : Nat) : AdvRes :=
    advLoGF sp.h64Phi sp.u64Phi w.jjEnd (fun j => Nat.add j w.kSup)
      (fun j => syLoCutFF sp.shiftK tO2 (Nat.add firstKnot (Nat.mul stepX j)))
      (loNeedWF w den shLo) curD rawLo 256 jLo 0
  let advHi (curD rawHi jHi : Nat) : AdvRes :=
    advHiGF sp.h64Phi sp.u64Phi w.jjEnd (fun j => Nat.add j w.kSup)
      (fun j => syHiCutFF sp.shiftK tO (Nat.add firstKnot (Nat.mul stepX j)))
      (hiAlwWF w den shHi) curD rawHi 256 jHi (Nat.shiftLeft 1 63) true
  let res := scanGridF sp pw dB w.jjEnd tO dCutW advLo advHi
    w.sliceDepth w.dStart tail (ScanSt.mk cnt0 deg0 w.jjStart lo0 w.jjStart hi0 true)
  res.ok && Nat.beq res.jLo expectedEnd && Nat.beq res.jHi expectedEnd
def chkWinsIF (sp : SYSpec) (dB pw modB modB2 dCA sqTrunc : Nat) :
    Nat → Nat → List SYWinSpec → Bool
  | _, _, [] => true
  | dPrev, remPrev, w :: ws =>
    let dCutW := dCW sp w
    Bool.rec
      false
      (let rem := incRemF dB modB modB2 sqTrunc dPrev remPrev w.dStart
       Bool.rec
         false
         (chkWinsIF sp dB pw modB modB2 dCA sqTrunc w.dStart rem ws)
         (chkWinPF sp dB pw modB modB2 sqTrunc rem w dCutW))
      (Nat.ble dPrev w.dStart && Nat.blt w.dStart dCutW &&
       Nat.ble dCutW (Nat.add w.dStart (Nat.shiftLeft 1 w.sliceDepth)) &&
       Nat.ble dCutW dCA)
def chkMulPF (pre : SYPreOcts) (sp : SYSpec) (wins : List SYWinSpec) : Bool :=
  Bool.rec
    false
    (let dB := Nat.mul sySlotW sp.K
     let stride := Nat.shiftLeft 1 sp.shiftK
     let sMsk := Nat.sub stride 1
     let lQ10 := Nat.sub (Nat.shiftLeft 1 (Nat.mul 10 sp.qp)) 1
     let maskOct := repK (Nat.sub 48 sp.shiftK) 1023 dB
     let maskHi := repK (Nat.sub 47 sp.shiftK) 1023 dB
     let pw := syPw sp.shiftK sp.hiSh
     let dCA := maxDCutWins sp wins
     let bs := bB7F pre sp dB stride sMsk lQ10 maskOct maskHi
     Bool.rec
       false
       (let sqTrunc := crossSq7 dB dCA bs
        let modB := Nat.sub (Nat.shiftLeft 1 dB) 1
        let modB2 := Nat.mul modB modB
        chkWinsIF sp dB pw modB modB2 dCA sqTrunc 0 0 wins)
       (hiBandsGe dCA bs))
    (Nat.blt 0 sp.K && Nat.blt 0 sp.qp)
def checkSYBud4Fast (sp : SYSpec) (b4 : SYBud4) (w10 w11 w12 w50 w51 w52 : Nat) : Bool :=
  chkB4PF (mkPreO w10 w11 w12 w50 w51 w52) sp b4
def checkSYMultiFast (sp : SYSpec) (w10 w11 w12 w50 w51 w52 : Nat) (wins : List SYWinSpec) : Bool :=
  chkMulPF (mkPreO w10 w11 w12 w50 w51 w52) sp wins
inductive SYBinItem where
  | bud4 (sp : SYSpec) (b4 : SYBud4)
  | multi (sp : SYSpec) (wins : List SYWinSpec)
def checkSYBinOne (pre : SYPreOcts) : SYBinItem → Bool
  | .bud4 sp b4 => Bool.rec false (chkB4PF pre sp b4) (sySpecOkFast sp)
  | .multi sp wins => Bool.rec false (chkMulPF pre sp wins) (sySpecOkFast sp)
def checkSYBinItems (pre : SYPreOcts) : List SYBinItem → Bool
  | [] => true
  | item :: rest => Bool.rec false (checkSYBinItems pre rest) (checkSYBinOne pre item)
def checkSYBinFast (w10 w11 w12 w50 w51 w52 : Nat) (items : List SYBinItem) : Bool :=
  let pre := mkPreO w10 w11 w12 w50 w51 w52
  checkSYBinItems pre items
def checkSYSingleMultiFast (sp : SYSpec) (w10 w11 w12 w50 w51 w52 : Nat) (wins : List SYWinSpec) : Bool :=
  Bool.rec false (checkSYMultiFast sp w10 w11 w12 w50 w51 w52 wins) (sySpecOkFast sp)
private theorem fNat_eq {α : Sort u} (x : Nat) (k : Nat → α) : forceNat x k = k x := by
  unfold forceNat; cases Nat.beq x 0 <;> rfl
private theorem fSm_eq {α : Sort u} (n : Nat) (k : Nat → α) : forceSmall n k = k n := by
  unfold forceSmall; cases n <;> rfl
private theorem sy_shl1_eq (n : Nat) : Nat.shiftLeft 1 n = 2 ^ n := by
  change 1 <<< n = 2 ^ n; exact Nat.one_shiftLeft n
private theorem sy_mask_eq (n : Nat) : Nat.sub (Nat.shiftLeft 1 n) 1 = 2 ^ n - 1 := by
  change (1 <<< n) - 1 = 2 ^ n - 1; rw [Nat.one_shiftLeft]
private theorem land_mod (x n : Nat) : Nat.land x (Nat.sub (Nat.shiftLeft 1 n) 1) = x % 2 ^ n := by
  rw [sy_mask_eq]; change x &&& (2 ^ n - 1) = x % 2 ^ n; exact Nat.and_two_pow_sub_one_eq_mod x n
private theorem sy_shr_div (x n : Nat) : Nat.shiftRight x n = x / 2 ^ n := Nat.shiftRight_eq_div_pow x n
private theorem sy_shl_mul (x n : Nat) : Nat.shiftLeft x n = x * 2 ^ n := by
  change x <<< n = x * 2 ^ n; exact Nat.shiftLeft_eq x n
private theorem sy_ble_true {a b : Nat} (h : Nat.ble a b = true) : a ≤ b := Nat.ble_eq.mp h
private theorem sy_ble_false {a b : Nat} (h : Nat.ble a b = false) : b < a := by
  have hne : ¬ a ≤ b := fun hle => by rw [Nat.ble_eq.mpr hle] at h; cases h
  omega
private theorem sy_blt_true {a b : Nat} (h : Nat.blt a b = true) : a < b := Nat.blt_eq.mp h
private theorem sy_blt_false {a b : Nat} (h : Nat.blt a b = false) : b ≤ a := by
  have hne : ¬ a < b := fun hlt => by rw [Nat.blt_eq.mpr hlt] at h; cases h
  omega
private theorem sy_beq_true {a b : Nat} (h : Nat.beq a b = true) : a = b := Nat.beq_eq.mp h
private theorem sy_beq_false {a b : Nat} (h : Nat.beq a b = false) : a ≠ b := by
  intro heq; rw [Nat.beq_eq.mpr heq] at h; cases h
private theorem brec_f {b c : Bool} (h : Bool.rec false b c = true) : c = true ∧ b = true := by
  cases c with
  | false => cases h
  | true => exact ⟨rfl, h⟩
private theorem sy_natEvery_cover (f : Nat → Bool) :
    ∀ (n first : Nat), natEvery f n first = true → ∀ i, first ≤ i → i < first + n → f i = true
  | 0, first, _, i, _, hhi => absurd hhi (by omega)
  | n + 1, first, h, i, hlo, hhi => by
    unfold natEvery at h
    cases hf : f first with
    | false => rw [hf] at h; cases h
    | true =>
      rw [hf] at h; simp only [↓reduceIte] at h
      by_cases heq : i = first
      · subst heq; exact hf
      · exact sy_natEvery_cover f n (first + 1) h i (by omega) (by omega)
theorem mNumFast_eq (j : Nat) : mNumFast j = mNumF j := rfl
theorem mNumSubFast_eq (sD jj : Nat) : mNumSubFast sD jj = mNumSubF sD jj := rfl
theorem bud2PFast_eq (b0 s1 b1 s2 j : Nat) : bud2PFast b0 s1 b1 s2 j = bud2PF b0 s1 b1 s2 j := by
  unfold bud2PFast bud2PF; simp only [fNat_eq]
theorem bud4AtFast_eq (b4 : SYBud4) (j : Nat) : bud4AtFast b4 j = bud4At b4 j := by
  unfold bud4AtFast bud4At; simp only [bud2PFast_eq]
theorem fastLogLoKnotFast_eq (p : Nat) : fLogLoKnF p = fastLogLoKnot p := rfl
theorem fastLogHiKnotFast_eq (p : Nat) : fLogHiKnF p = fastLogHiKnot p := rfl
theorem fastLogLoSmallFast_eq (p : Nat) : fLogLoSmF p = fastLogLo p := rfl
theorem syFastDegFast_eq (shiftK offset p : Nat) : syDegFF shiftK offset p = syFastDeg shiftK offset p := rfl
theorem syLoCutFastFast_eq (shiftK tO2 x : Nat) : syLoCutFF shiftK tO2 x = syLoCutFast shiftK tO2 x := rfl
theorem syHiCutFastFast_eq (shiftK tO x : Nat) : syHiCutFF shiftK tO x = syHiCutFast shiftK tO x := rfl
private theorem flt_all_ite (p body : Nat → Bool) :
    ∀ (l : List Nat), (l.filter p).all body = l.all (fun r => if p r = true then body r else true)
  | [] => rfl
  | r :: rs => by
    unfold List.filter
    cases hp : p r with
    | false =>
      dsimp only
      rw [List.all_cons]; simp only [hp, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
      exact flt_all_ite p body rs
    | true =>
      dsimp only
      rw [List.all_cons, List.all_cons]; simp only [hp, ↓reduceIte]
      rw [flt_all_ite p body rs]
private theorem list_all_congr {f g : Nat → Bool} (h : ∀ x, f x = g x) :
    ∀ (l : List Nat), l.all f = l.all g
  | [] => rfl
  | x :: xs => by rw [List.all_cons, List.all_cons, h x, list_all_congr h xs]
theorem sySpecOkFast_eq (sp : SYSpec) : sySpecOkFast sp = sySpecOk sp := by
  unfold sySpecOkFast sySpecOk totientFast sySpecCopOneOk sySpecCopPairOk
  dsimp only
  let cop := (List.range sp.q).filter fun r => Nat.beq (Nat.gcd r sp.q) 1
  have hlast : cop.all (fun r =>
      Nat.blt (codeOf sp.codeTbl r) sp.K &&
      Nat.beq (cBitOf sp.cBitTbl r) (Nat.mul sySlotW (codeOf sp.codeTbl r)) &&
      Nat.blt (codeOf sp.idxTbl r) sp.phi &&
      cop.all (fun r2 =>
        let c12 := Nat.add (codeOf sp.codeTbl r) (codeOf sp.codeTbl r2)
        Nat.blt c12 sp.K &&
        Nat.beq (foldIdx3D sp.m0 sp.m1 sp.m2 c12) (codeOf sp.idxTbl (Nat.mod (Nat.mul r r2) sp.q)) &&
        (Nat.beq r r2 || !Nat.beq (codeOf sp.idxTbl r) (codeOf sp.idxTbl r2)))) =
    ((List.range sp.q).all fun r =>
      if Nat.beq (Nat.gcd r sp.q) 1 then
        Nat.blt (codeOf sp.codeTbl r) sp.K &&
        Nat.beq (cBitOf sp.cBitTbl r) (Nat.mul sySlotW (codeOf sp.codeTbl r)) &&
        Nat.blt (codeOf sp.idxTbl r) sp.phi &&
        ((List.range sp.q).all fun r2 =>
          if Nat.beq (Nat.gcd r2 sp.q) 1 then
            let c12 := Nat.add (codeOf sp.codeTbl r) (codeOf sp.codeTbl r2)
            Nat.blt c12 sp.K &&
            Nat.beq (foldIdx3D sp.m0 sp.m1 sp.m2 c12) (codeOf sp.idxTbl (Nat.mod (Nat.mul r r2) sp.q)) &&
            (Nat.beq r r2 || !Nat.beq (codeOf sp.idxTbl r) (codeOf sp.idxTbl r2))
          else true)
      else true) := by
    dsimp only [cop]
    rw [flt_all_ite]
    apply list_all_congr
    intro r
    cases Nat.beq (Nat.gcd r sp.q) 1 with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      rw [flt_all_ite]
  rw [hlast]
theorem sySpecOkFast_sound {sp : SYSpec} (h : sySpecOkFast sp = true) : sySpecOk sp = true := by
  rw [← sySpecOkFast_eq]; exact h
private theorem mergePolyPair_cps {α : Sort u} (dB : Nat) (a b : PolyPair) (k : Nat → Nat → α) :
    mergePolyB dB a.d a.p b.d b.p k = k (mrgPP dB a b).d (mrgPP dB a b).p := by
  unfold mergePolyB mrgPP
  cases Nat.beq a.p 0 with
  | true => rfl
  | false =>
    dsimp only
    cases Nat.beq b.p 0 with
    | true => rfl
    | false =>
      dsimp only
      cases Nat.ble a.d b.d <;> rfl
private theorem pack16x4Fast_cps {α : Sort u}
    (leafF : Nat → Nat → PolyPair)
    (leafC : Nat → Nat → (Nat → Nat → α) → α)
    (hleaf : ∀ b w (k : Nat → Nat → α), leafC b w k = k (leafF b w).d (leafF b w).p)
    (dB base w : Nat) (k : Nat → Nat → α) :
    pack16x4 leafC dB base w k =
      k (p16x4F leafF dB base w).d (p16x4F leafF dB base w).p := by
  unfold pack16x4 p16x4F
  cases Nat.beq w 0 with
  | true => rfl
  | false =>
    dsimp only
    rw [hleaf, hleaf, hleaf, hleaf, mergePolyPair_cps, mergePolyPair_cps, mergePolyPair_cps]
private theorem pack64x4Fast_cps {α : Sort u}
    (leafF : Nat → Nat → PolyPair)
    (leafC : Nat → Nat → (Nat → Nat → α) → α)
    (hleaf : ∀ b w (k : Nat → Nat → α), leafC b w k = k (leafF b w).d (leafF b w).p)
    (dB base w : Nat) (k : Nat → Nat → α) :
    pack64x4 leafC dB base w k =
      k (p64x4F leafF dB base w).d (p64x4F leafF dB base w).p := by
  unfold pack64x4 p64x4F
  cases Nat.beq w 0 with
  | true => rfl
  | false =>
    dsimp only
    rw [hleaf, hleaf, hleaf, hleaf, mergePolyPair_cps, mergePolyPair_cps, mergePolyPair_cps]
private theorem v4_packTileSmallFast_cps {α : Sort u}
    (q dB shiftK sMsk offset cBitTbl branch base bits : Nat) (k : Nat → Nat → α) :
    v4_packTileSmall q dB shiftK sMsk offset cBitTbl branch base bits k =
      k (pTileSmF q dB shiftK sMsk offset cBitTbl branch base bits).d
        (pTileSmF q dB shiftK sMsk offset cBitTbl branch base bits).p := by
  unfold v4_packTileSmall pTileSmF
  cases Nat.beq bits 0 with
  | true => rfl
  | false =>
    dsimp only
    have hex : ∀ b w (k' : Nat → Nat → α),
        packExact16 q dB shiftK offset cBitTbl branch b w k' =
          k' (pEx16F q dB shiftK offset cBitTbl branch b w).d
             (pEx16F q dB shiftK offset cBitTbl branch b w).p := by
      intro b w k'; unfold packExact16 pEx16F
      cases Nat.beq w 0 with
      | true => rfl
      | false => dsimp only; simp only [syFastDegFast_eq]
    have hax : ∀ b w (k' : Nat → Nat → α),
        packAxis collect16 q dB shiftK sMsk offset cBitTbl branch b w k' =
          k' (pAx16F q dB shiftK sMsk offset cBitTbl branch b w).d
             (pAx16F q dB shiftK sMsk offset cBitTbl branch b w).p := by
      intro b w k'; unfold packAxis pAx16F
      cases Nat.beq w 0 with
      | true => rfl
      | false => dsimp only; simp only [fastLogLoSmallFast_eq]
    cases Nat.ble 196608 (Nat.add (Nat.mul 6 base) branch) with
    | false => exact pack64x4Fast_cps _ _ (fun b w k' => pack16x4Fast_cps _ _ hex dB b w k') dB base bits k
    | true => exact pack64x4Fast_cps _ _ (fun b w k' => pack16x4Fast_cps _ _ hax dB b w k') dB base bits k
private theorem v4_buildPolySmallFast_cps {α : Sort u}
    (q dB shiftK sMsk offset cBitTbl branch d base w : Nat) (k : Nat → Nat → α) :
    v4_buildPolySmall q dB shiftK sMsk offset cBitTbl branch d base w k =
      k (bPolySmF q dB shiftK sMsk offset cBitTbl branch d base w).d
        (bPolySmF q dB shiftK sMsk offset cBitTbl branch d base w).p := by
  induction d generalizing base w k with
  | zero => exact v4_packTileSmallFast_cps q dB shiftK sMsk offset cBitTbl branch base w k
  | succ d ih =>
    have hL : v4_buildPolySmall q dB shiftK sMsk offset cBitTbl branch (d + 1) base w k =
        Bool.rec
          (let half := Nat.shiftLeft 1 (Nat.add 8 d)
           let lo := Nat.land w (Nat.sub (Nat.shiftLeft 1 half) 1)
           let hi := Nat.shiftRight w half
           brk (v4_buildPolySmall q dB shiftK sMsk offset cBitTbl branch d base lo fun dL pL =>
             brk (v4_buildPolySmall q dB shiftK sMsk offset cBitTbl branch d (Nat.add base half) hi fun dR pR =>
               mergePolyB dB dL pL dR pR k)))
          (k 0 0) (Nat.beq w 0) := rfl
    have hR : bPolySmF q dB shiftK sMsk offset cBitTbl branch (d + 1) base w =
        Bool.rec
          (let half := Nat.shiftLeft 1 (Nat.add 8 d)
           let lo := Nat.land w (Nat.sub (Nat.shiftLeft 1 half) 1)
           let hi := Nat.shiftRight w half
           mrgPP dB
             (bPolySmF q dB shiftK sMsk offset cBitTbl branch d base lo)
             (bPolySmF q dB shiftK sMsk offset cBitTbl branch d (Nat.add base half) hi))
          (PolyPair.mk 0 0) (Nat.beq w 0) := rfl
    rw [hL, hR]; dsimp only [brk]
    cases Nat.beq w 0 with
    | true => rfl
    | false =>
      dsimp only
      rw [ih base _ _, ih _ _ _, mergePolyPair_cps]
private theorem foldModSkip10_eq {qp lQ10 slLen slSp : Nat}
    (hqp : 0 < qp) (hlQ : lQ10 = 2 ^ (10 * qp) - 1) (hsl : slSp < 2 ^ (10 * slLen)) :
    foldModSkip10 qp lQ10 slLen slSp = Nat.mod slSp lQ10 := by
  unfold foldModSkip10
  cases hb : Nat.blt slLen qp with
  | false => rfl
  | true =>
    have hlt : slLen < qp := sy_blt_true hb
    have hexp : 10 * slLen + 10 ≤ 10 * qp := by omega
    have hpow : 2 ^ (10 * slLen + 10) ≤ 2 ^ (10 * qp) := Nat.pow_le_pow_right (by decide) hexp
    rw [Nat.pow_add] at hpow
    have hpos : 0 < 2 ^ (10 * slLen) := Nat.two_pow_pos _
    have h10 : (2 ^ 10 : Nat) = 1024 := by decide
    rw [h10] at hpow
    have hsl_lt : slSp < lQ10 := by omega
    exact (Nat.mod_eq_of_lt hsl_lt).symm
private theorem rotW10ZeroSkip_eq {qp lQ10 x sh : Nat}
    (hqp : 0 < qp) (hlQ : lQ10 = 2 ^ (10 * qp) - 1) :
    rotW10ZeroSkip qp lQ10 (Nat.mod x lQ10) sh = rotW 10 qp lQ10 (Nat.mod x lQ10) sh := by
  let u := Nat.mod x lQ10
  have hpow1 : 2 ≤ 2 ^ (10 * qp) := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ 10 * qp by omega)
  have hlQ_pos : 0 < lQ10 := by omega
  have hu_lq : u < lQ10 := Nat.mod_lt x hlQ_pos
  have hu : u < 2 ^ (10 * qp) := by omega
  change rotW10ZeroSkip qp lQ10 u sh = rotW 10 qp lQ10 u sh
  unfold rotW10ZeroSkip
  cases h0 : Nat.beq sh 0 with
  | false => rfl
  | true =>
    have hsh : sh = 0 := sy_beq_true h0
    subst hsh; dsimp only
    unfold rotW
    have hm0 : Nat.mul 10 0 = 0 := rfl
    have hs0 : Nat.sub qp 0 = qp := Nat.sub_zero qp
    have hmq : Nat.mul 10 qp = 10 * qp := rfl
    rw [hm0, hs0, hmq]
    have hshl0 : Nat.shiftLeft u 0 = u := by rw [sy_shl_mul, Nat.pow_zero, Nat.mul_one]
    have hland : Nat.land u lQ10 = u := by
      rw [hlQ]; change u &&& (2 ^ (10 * qp) - 1) = u
      rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hu]
    have hshr : Nat.shiftRight u (10 * qp) = 0 := by rw [sy_shr_div, Nat.div_eq_of_lt hu]
    rw [hshl0, hland, hshr]
    change u = u ||| 0; exact (Nat.or_zero u).symm
private theorem v4_sliceLoop10Fast_eq {qp lQ10 : Nat}
    (hqp : 0 < qp) (hlQ : lQ10 = 2 ^ (10 * qp) - 1)
    (dB stride baseOff rem0 slope6 len fuel iCur dCur spRem acc : Nat) :
    slLoop10F qp lQ10 dB stride baseOff rem0 slope6 len fuel iCur dCur spRem acc =
      v4_sliceLoop10Pre qp lQ10 dB stride baseOff rem0 slope6 len fuel iCur dCur spRem acc := by
  induction fuel generalizing iCur dCur spRem acc with
  | zero => rfl
  | succ fuel ih =>
    have hL : slLoop10F qp lQ10 dB stride baseOff rem0 slope6 len (fuel + 1) iCur dCur spRem acc =
        Bool.rec
          (let target := Nat.mul (Nat.add dCur 1) stride
           let rawCut := Nat.div (Nat.add (Nat.sub target rem0) (Nat.sub slope6 1)) slope6
           let nextCut := Bool.rec len rawCut (Nat.ble rawCut len)
           let slLen := Nat.sub nextCut iCur
           let slBits10 := Nat.mul 10 slLen
           let slSp := Nat.land spRem (Nat.sub (Nat.shiftLeft 1 slBits10) 1)
           let spNext := Nat.shiftRight spRem slBits10
           let acc' :=
             Bool.rec
               (let folded := foldModSkip10 qp lQ10 slLen slSp
                let rot := rotW10ZeroSkip qp lQ10 folded (Nat.mod (Nat.add baseOff iCur) qp)
                Nat.add acc (Nat.shiftLeft rot (Nat.mul dB dCur)))
               acc (Nat.beq slSp 0)
           slLoop10F qp lQ10 dB stride baseOff rem0 slope6 len fuel nextCut (Nat.add dCur 1) spNext acc')
          acc (Nat.ble len iCur || Nat.beq spRem 0) := rfl
    have hR : v4_sliceLoop10Pre qp lQ10 dB stride baseOff rem0 slope6 len (fuel + 1) iCur dCur spRem acc =
        Bool.rec
          (let target := Nat.mul (Nat.add dCur 1) stride
           let rawCut := Nat.div (Nat.add (Nat.sub target rem0) (Nat.sub slope6 1)) slope6
           let nextCut := Bool.rec len rawCut (Nat.ble rawCut len)
           let slLen := Nat.sub nextCut iCur
           let slBits10 := Nat.mul 10 slLen
           forceNat (Nat.land spRem (Nat.sub (Nat.shiftLeft 1 slBits10) 1)) fun slSp =>
           forceNat (Nat.shiftRight spRem slBits10) fun spNext =>
           let acc' :=
             Bool.rec
               (forceNat (Nat.mod slSp lQ10) fun folded =>
                forceNat (rotW 10 qp lQ10 folded (Nat.mod (Nat.add baseOff iCur) qp)) fun rot =>
                Nat.add acc (Nat.shiftLeft rot (Nat.mul dB dCur)))
               acc (Nat.beq slSp 0)
           v4_sliceLoop10Pre qp lQ10 dB stride baseOff rem0 slope6 len fuel nextCut (Nat.add dCur 1) spNext acc')
          acc (Nat.ble len iCur || Nat.beq spRem 0) := rfl
    rw [hL, hR]; simp only [fNat_eq]
    cases Nat.ble len iCur || Nat.beq spRem 0 with
    | true => rfl
    | false =>
      dsimp only
      let nextCut : Nat := Bool.rec len (Nat.div (Nat.add (Nat.sub (Nat.mul (Nat.add dCur 1) stride) rem0) (Nat.sub slope6 1)) slope6)
        (Nat.ble (Nat.div (Nat.add (Nat.sub (Nat.mul (Nat.add dCur 1) stride) rem0) (Nat.sub slope6 1)) slope6) len)
      let slLen := Nat.sub nextCut iCur
      let slBits10 := Nat.mul 10 slLen
      let slSp := Nat.land spRem (Nat.sub (Nat.shiftLeft 1 slBits10) 1)
      have hsl : slSp < 2 ^ (10 * slLen) := by
        dsimp only [slSp, slBits10]; rw [land_mod]
        exact Nat.mod_lt spRem (Nat.two_pow_pos (10 * slLen))
      rw [foldModSkip10_eq hqp hlQ hsl, rotW10ZeroSkip_eq hqp hlQ]
      exact ih nextCut (Nat.add dCur 1) _ _
private theorem evalPreOctTree_mk_cps {α : Sort u}
    {qp lQ10 : Nat} (hqp : 0 < qp) (hlQ : lQ10 = 2 ^ (10 * qp) - 1)
    (spFn : Nat → Nat) (tileLog tileLen dB shiftK stride sMsk offset branch rotOff d base w : Nat)
    (k : Nat → Nat → α) :
    v4_buildHiPre spFn tileLog tileLen qp lQ10 dB shiftK stride sMsk offset branch rotOff d base w k =
      let r := evPreOct tileLen qp lQ10 dB shiftK stride sMsk offset rotOff
        (mkOctT spFn tileLog branch d base w)
      k r.d r.p := by
  induction d generalizing base w k with
  | zero =>
    have hL : v4_buildHiPre spFn tileLog tileLen qp lQ10 dB shiftK stride sMsk offset branch rotOff 0 base w k =
        v4_packAxis10Pre spFn tileLen qp lQ10 dB shiftK stride sMsk offset branch rotOff base w k := rfl
    have hR : mkOctT spFn tileLog branch 0 base w = mkOctL spFn branch base w := rfl
    rw [hL, hR]; unfold v4_packAxis10Pre mkOctL
    cases Nat.beq w 0 with
    | true => rfl
    | false =>
      dsimp only [evPreOct]
      simp only [fNat_eq, v4_sliceLoop10Fast_eq hqp hlQ]; rfl
  | succ d ih =>
    have hL : v4_buildHiPre spFn tileLog tileLen qp lQ10 dB shiftK stride sMsk offset branch rotOff (d + 1) base w k =
        Bool.rec
          (let half := Nat.shiftLeft 1 (Nat.add tileLog d)
           let lo := Nat.land w (Nat.sub (Nat.shiftLeft 1 half) 1)
           let hi := Nat.shiftRight w half
           brk (v4_buildHiPre spFn tileLog tileLen qp lQ10 dB shiftK stride sMsk offset branch rotOff d base lo fun dL pL =>
             brk (v4_buildHiPre spFn tileLog tileLen qp lQ10 dB shiftK stride sMsk offset branch rotOff d (Nat.add base half) hi fun dR pR =>
               mergePolyB dB dL pL dR pR k)))
          (k 0 0) (Nat.beq w 0) := rfl
    have hR : mkOctT spFn tileLog branch (d + 1) base w =
        Bool.rec
          (let half := Nat.shiftLeft 1 (Nat.add tileLog d)
           let lo := Nat.land w (Nat.sub (Nat.shiftLeft 1 half) 1)
           let hi := Nat.shiftRight w half
           OctTree.node (mkOctT spFn tileLog branch d base lo) (mkOctT spFn tileLog branch d (Nat.add base half) hi))
          OctTree.zero (Nat.beq w 0) := rfl
    rw [hL, hR]; dsimp only [brk]
    cases Nat.beq w 0 with
    | true => rfl
    | false =>
      dsimp only [evPreOct]
      rw [ih base _ _, ih _ _ _, mergePolyPair_cps]
private theorem evalOctaveBothPreFast_cps {α : Sort u}
    {sp : SYSpec} {lQ10 : Nat} (hqp : 0 < sp.qp) (hlQ : lQ10 = 2 ^ (10 * sp.qp) - 1)
    (spFn : Nat → Nat) (tileLog tileLen dB stride sMsk mask10 d base w1 w5 : Nat)
    (k : Nat → Nat → α) :
    v4_buildOctaveBothPre spFn tileLog tileLen sp dB stride sMsk lQ10 mask10 d base w1 w5 k =
      let r := evOctPreF tileLen sp dB stride sMsk lQ10 mask10
        (mkOctT spFn tileLog 1 d base w1) (mkOctT spFn tileLog 5 d base w5)
      k r.d r.p := by
  unfold v4_buildOctaveBothPre evOctPreF
  cases Nat.beq sp.sh5 0 with
  | false =>
    dsimp only
    rw [evalPreOctTree_mk_cps hqp hlQ spFn tileLog tileLen dB sp.shiftK stride sMsk sp.offset 1 0 d base w1 _,
        evalPreOctTree_mk_cps hqp hlQ spFn tileLog tileLen dB sp.shiftK stride sMsk sp.offset 5 sp.sh5 d base w5 _,
        mergePolyPair_cps]
    simp only [fNat_eq]
  | true =>
    dsimp only
    rw [evalPreOctTree_mk_cps hqp hlQ spFn tileLog tileLen dB sp.shiftK stride sMsk sp.offset 1 0 d base w1 _]
    dsimp only; simp only [fNat_eq]
    rw [evalPreOctTree_mk_cps hqp hlQ spFn tileLog tileLen dB sp.shiftK stride sMsk sp.offset 5 0 d base w5 _]
    dsimp only
    exact mergePolyPair_cps dB
      (PolyPair.mk (evPreOct tileLen sp.qp lQ10 dB sp.shiftK stride sMsk sp.offset 0 (mkOctT spFn tileLog 1 d base w1)).d
        (scatterBranchGo sp.q dB sp.cBitTbl 1 mask10 (evPreOct tileLen sp.qp lQ10 dB sp.shiftK stride sMsk sp.offset 0 (mkOctT spFn tileLog 1 d base w1)).p sp.qp 0))
      (PolyPair.mk (evPreOct tileLen sp.qp lQ10 dB sp.shiftK stride sMsk sp.offset 0 (mkOctT spFn tileLog 5 d base w5)).d
        (scatterBranchGo sp.q dB sp.cBitTbl 5 mask10 (evPreOct tileLen sp.qp lQ10 dB sp.shiftK stride sMsk sp.offset 0 (mkOctT spFn tileLog 5 d base w5)).p sp.qp 0)) k
private def ppVal (dB : Nat) (a : PolyPair) : Nat :=
  Nat.shiftLeft a.p (Nat.mul dB a.d)
private theorem polyPairVal_eq (dB : Nat) (a : PolyPair) :
    ppVal dB a = a.p * 2 ^ (dB * a.d) :=
  sy_shl_mul a.p (dB * a.d)
private theorem mergePolyPair_val (dB : Nat) (a b : PolyPair) :
    ppVal dB (mrgPP dB a b) = ppVal dB a + ppVal dB b := by
  rw [polyPairVal_eq, polyPairVal_eq, polyPairVal_eq]
  unfold mrgPP
  cases ha0 : Nat.beq a.p 0 with
  | true =>
    have hp := sy_beq_true ha0; dsimp only; rw [hp, Nat.zero_mul, Nat.zero_add]
  | false =>
    dsimp only
    cases hb0 : Nat.beq b.p 0 with
    | true =>
      have hp := sy_beq_true hb0; dsimp only; rw [hp, Nat.zero_mul, Nat.add_zero]
    | false =>
      dsimp only
      cases hle : Nat.ble a.d b.d with
      | true =>
        have hd := sy_ble_true hle; dsimp only
        rw [sy_shl_mul]
        change (a.p + b.p * 2 ^ (dB * (b.d - a.d))) * 2 ^ (dB * a.d) =
          a.p * 2 ^ (dB * a.d) + b.p * 2 ^ (dB * b.d)
        rw [Nat.add_mul, Nat.mul_assoc b.p, ← Nat.pow_add, ← Nat.mul_add dB (b.d - a.d) a.d,
            show b.d - a.d + a.d = b.d by omega]
      | false =>
        have hd := sy_ble_false hle; dsimp only
        rw [sy_shl_mul]
        change (b.p + a.p * 2 ^ (dB * (a.d - b.d))) * 2 ^ (dB * b.d) =
          a.p * 2 ^ (dB * a.d) + b.p * 2 ^ (dB * b.d)
        rw [Nat.add_mul, Nat.mul_assoc a.p, ← Nat.pow_add, ← Nat.mul_add dB (a.d - b.d) b.d,
            show a.d - b.d + b.d = a.d by omega, Nat.add_comm]
private theorem pSmF_z (q dB shiftK sMsk offset cBitTbl branch : Nat) :
    ∀ (d base : Nat),
      ppVal dB (bPolySmF q dB shiftK sMsk offset cBitTbl branch d base 0) = 0
  | 0, base => by
    have h0 : bPolySmF q dB shiftK sMsk offset cBitTbl branch 0 base 0 = PolyPair.mk 0 0 := rfl
    rw [h0, polyPairVal_eq]; dsimp only; rw [Nat.zero_mul]
  | d + 1, base => by
    have hs : bPolySmF q dB shiftK sMsk offset cBitTbl branch (d + 1) base 0 = PolyPair.mk 0 0 := rfl
    rw [hs, polyPairVal_eq]; dsimp only; rw [Nat.zero_mul]
private theorem pSmF_unr (q dB shiftK sMsk offset cBitTbl branch d base w : Nat) :
    let half := Nat.shiftLeft 1 (Nat.add 8 d)
    let lo := Nat.land w (Nat.sub (Nat.shiftLeft 1 half) 1)
    let hi := Nat.shiftRight w half
    ppVal dB (bPolySmF q dB shiftK sMsk offset cBitTbl branch (d + 1) base w) =
      ppVal dB (bPolySmF q dB shiftK sMsk offset cBitTbl branch d base lo) +
      ppVal dB (bPolySmF q dB shiftK sMsk offset cBitTbl branch d (Nat.add base half) hi) := by
  dsimp only
  have hstep : bPolySmF q dB shiftK sMsk offset cBitTbl branch (d + 1) base w =
      Bool.rec
        (let half := Nat.shiftLeft 1 (Nat.add 8 d)
         let lo := Nat.land w (Nat.sub (Nat.shiftLeft 1 half) 1)
         let hi := Nat.shiftRight w half
         mrgPP dB
           (bPolySmF q dB shiftK sMsk offset cBitTbl branch d base lo)
           (bPolySmF q dB shiftK sMsk offset cBitTbl branch d (Nat.add base half) hi))
        (PolyPair.mk 0 0) (Nat.beq w 0) := rfl
  rw [hstep]
  cases hw : Nat.beq w 0 with
  | false => dsimp only; exact mergePolyPair_val dB _ _
  | true =>
    dsimp only
    have hw0 := sy_beq_true hw; subst hw0
    have hlo : Nat.land 0 (Nat.sub (Nat.shiftLeft 1 (Nat.shiftLeft 1 (Nat.add 8 d))) 1) = 0 := by
      rw [land_mod, Nat.zero_mod]
    have hhi : Nat.shiftRight 0 (Nat.shiftLeft 1 (Nat.add 8 d)) = 0 := by
      rw [sy_shr_div, Nat.zero_div]
    rw [hlo, hhi, pSmF_z, pSmF_z]
    unfold ppVal; dsimp only; rw [sy_shl_mul, Nat.zero_mul]
private theorem buildBands012Fast_val {sp : SYSpec} {lQ10 : Nat}
    (hqp : 0 < sp.qp) (hlQ : lQ10 = 2 ^ (10 * sp.qp) - 1)
    (w10 w11 w12 w50 w51 w52 dB stride sMsk maskOct : Nat) :
    let pre := mkPreO w10 w11 w12 w50 w51 w52
    let b012 := bB012F pre sp dB stride sMsk lQ10 maskOct
    buildSY0to64k sp dB stride sMsk lQ10 maskOct w10 w50 (fun d p => ppVal dB (PolyPair.mk d p)) =
      ppVal dB b012.1 + ppVal dB b012.2.1 + ppVal dB b012.2.2 := by
  dsimp only
  unfold buildSY0to64k bB012F mkPreO
  cases Nat.beq sp.shiftK 32 with
  | true =>
    dsimp only
    rw [v4_buildPolySmallFast_cps, v4_buildPolySmallFast_cps, mergePolyPair_cps, mergePolyPair_val]
    have u1_8 := pSmF_unr sp.q dB sp.shiftK sMsk sp.offset sp.cBitTbl 1 7 0 (Nat.land w10 (Nat.sub (Nat.shiftLeft 1 65536) 1))
    have u5_8 := pSmF_unr sp.q dB sp.shiftK sMsk sp.offset sp.cBitTbl 5 7 0 (Nat.land w50 (Nat.sub (Nat.shiftLeft 1 65536) 1))
    have hsh7 : Nat.shiftLeft 1 (Nat.add 8 7) = 32768 := rfl
    have hsh6 : Nat.shiftLeft 1 (Nat.add 8 6) = 16384 := rfl
    have h0_32 : Nat.add 0 32768 = 32768 := rfl
    have h0_16 : Nat.add 0 16384 = 16384 := rfl
    dsimp only at u1_8 u5_8
    rw [hsh7, h0_32] at u1_8 u5_8
    have u1_7 := pSmF_unr sp.q dB sp.shiftK sMsk sp.offset sp.cBitTbl 1 6 0 (Nat.land (Nat.land w10 (Nat.sub (Nat.shiftLeft 1 65536) 1)) (Nat.sub (Nat.shiftLeft 1 32768) 1))
    have u5_7 := pSmF_unr sp.q dB sp.shiftK sMsk sp.offset sp.cBitTbl 5 6 0 (Nat.land (Nat.land w50 (Nat.sub (Nat.shiftLeft 1 65536) 1)) (Nat.sub (Nat.shiftLeft 1 32768) 1))
    dsimp only at u1_7 u5_7
    rw [hsh6, h0_16] at u1_7 u5_7
    rw [u1_8, u5_8, u1_7, u5_7, mergePolyPair_val, mergePolyPair_val, mergePolyPair_val]
    omega
  | false =>
    dsimp only
    cases Nat.beq sp.shiftK 33 with
    | true =>
      dsimp only
      rw [v4_buildPolySmallFast_cps, v4_buildPolySmallFast_cps, mergePolyPair_cps,
          evalOctaveBothPreFast_cps hqp hlQ, mergePolyPair_cps, mergePolyPair_val, mergePolyPair_val]
      have u1_7 := pSmF_unr sp.q dB sp.shiftK sMsk sp.offset sp.cBitTbl 1 6 0 (Nat.land w10 (Nat.sub (Nat.shiftLeft 1 32768) 1))
      have u5_7 := pSmF_unr sp.q dB sp.shiftK sMsk sp.offset sp.cBitTbl 5 6 0 (Nat.land w50 (Nat.sub (Nat.shiftLeft 1 32768) 1))
      have hsh6 : Nat.shiftLeft 1 (Nat.add 8 6) = 16384 := rfl
      have h0_16 : Nat.add 0 16384 = 16384 := rfl
      dsimp only at u1_7 u5_7
      rw [hsh6, h0_16] at u1_7 u5_7
      rw [u1_7, u5_7, mergePolyPair_val, mergePolyPair_val]
      omega
    | false =>
      dsimp only
      rw [v4_buildPolySmallFast_cps, v4_buildPolySmallFast_cps, mergePolyPair_cps,
          evalOctaveBothPreFast_cps hqp hlQ, evalOctaveBothPreFast_cps hqp hlQ,
          mergePolyPair_cps, mergePolyPair_cps, mergePolyPair_val, mergePolyPair_val]
private theorem dvd_band_val {dB d1 : Nat} {b : PolyPair} (h : bandGe d1 b = true) :
    2 ^ (dB * d1) ∣ ppVal dB b := by
  unfold bandGe at h; rw [polyPairVal_eq]
  rcases Bool.or_eq_true_iff.mp h with hp0 | hd
  · rw [sy_beq_true hp0, Nat.zero_mul]; exact ⟨0, by simp⟩
  · have hle : dB * d1 ≤ dB * b.d := Nat.mul_le_mul_left dB (sy_ble_true hd)
    refine ⟨b.p * 2 ^ (dB * b.d - dB * d1), ?_⟩
    calc b.p * 2 ^ (dB * b.d)
        = b.p * 2 ^ (dB * d1 + (dB * b.d - dB * d1)) := by congr 2; omega
      _ = b.p * (2 ^ (dB * d1) * 2 ^ (dB * b.d - dB * d1)) := by rw [Nat.pow_add]
      _ = 2 ^ (dB * d1) * (b.p * 2 ^ (dB * b.d - dB * d1)) := by
          rw [← Nat.mul_assoc, Nat.mul_comm b.p (2 ^ (dB * d1)), Nat.mul_assoc]
private theorem crossTerm_mod_eq (dB dCut l0 : Nat) (b : PolyPair) :
    crossTerm dB dCut l0 b % 2 ^ (dB * dCut) =
      (2 * (ppVal dB b * l0)) % 2 ^ (dB * dCut) := by
  let K := 2 ^ (dB * dCut)
  rw [polyPairVal_eq]; unfold crossTerm
  cases hc : (Nat.beq b.p 0 || Nat.ble dCut b.d) with
  | true =>
    dsimp only; rw [Nat.zero_mod]; symm
    rcases Bool.or_eq_true_iff.mp hc with hp0 | hd
    · rw [sy_beq_true hp0, Nat.zero_mul, Nat.zero_mul, Nat.mul_zero, Nat.zero_mod]
    · have hle : dB * dCut ≤ dB * b.d := Nat.mul_le_mul_left dB (sy_ble_true hd)
      have hK : 2 ^ (dB * b.d) = K * 2 ^ (dB * b.d - dB * dCut) := by
        dsimp only [K]; rw [← Nat.pow_add, show dB * dCut + (dB * b.d - dB * dCut) = dB * b.d by omega]
      rw [hK]
      have hmul : 2 * (b.p * (K * 2 ^ (dB * b.d - dB * dCut)) * l0) =
          0 + K * (2 * b.p * 2 ^ (dB * b.d - dB * dCut) * l0) := by
        rw [Nat.zero_add]
        simp only [Nat.mul_assoc, Nat.mul_left_comm]
      rw [hmul, Nat.add_mul_mod_self_left, Nat.zero_mod]
  | false =>
    dsimp only
    have hnot : ¬(Nat.beq b.p 0 = true ∨ Nat.ble dCut b.d = true) := by
      rw [← Bool.or_eq_true_iff, hc]; decide
    have hdr_lt : b.d < dCut := by
      cases hbd : Nat.ble dCut b.d with
      | false => exact sy_ble_false hbd
      | true => exact False.elim (hnot (Or.inr hbd))
    rw [land_mod, sy_shl_mul]
    let remBits := dB * (dCut - b.d)
    let M := 2 ^ remBits
    let D := 2 ^ (dB * b.d)
    have hDM : D * M = K := by
      dsimp only [D, M, K, remBits]
      rw [← Nat.pow_add, ← Nat.mul_add, show b.d + (dCut - b.d) = dCut by omega]
    have hsplit : l0 % M + M * (l0 / M) = l0 := Nat.mod_add_div l0 M
    have hsh1 : 2 ^ (Nat.add (Nat.mul dB b.d) 1) = D * 2 := by
      change 2 ^ (dB * b.d + 1) = D * 2; rw [Nat.pow_succ]
    change (b.p * (l0 % M) * 2 ^ (Nat.add (Nat.mul dB b.d) 1)) % K = (2 * (b.p * D * l0)) % K
    rw [hsh1]
    have hlhs : b.p * (l0 % M) * (D * 2) = 2 * (b.p * D * (l0 % M)) := by
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    have hrhs : 2 * (b.p * D * l0) = 2 * (b.p * D * (l0 % M)) + K * (2 * b.p * (l0 / M)) := by
      calc 2 * (b.p * D * l0)
          = 2 * (b.p * D * (l0 % M + M * (l0 / M))) := by rw [hsplit]
        _ = 2 * (b.p * D * (l0 % M)) + 2 * (b.p * D * (M * (l0 / M))) := by
            rw [Nat.mul_add (b.p * D), Nat.mul_add 2]
        _ = 2 * (b.p * D * (l0 % M)) + (D * M) * (2 * b.p * (l0 / M)) := by
            congr 1; simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        _ = 2 * (b.p * D * (l0 % M)) + K * (2 * b.p * (l0 / M)) := by rw [hDM]
    rw [hlhs, hrhs, Nat.add_mul_mod_self_left]
private theorem crossSq7_mod_eq {dB dCut : Nat} {bs : Bands7} (hhi : hiBandsGe dCut bs = true) :
    let poly :=
      ppVal dB bs.b0 + ppVal dB bs.b1 + ppVal dB bs.b2 +
      ppVal dB bs.b3 + ppVal dB bs.b4 + ppVal dB bs.b5 +
      ppVal dB bs.b6
    crossSq7 dB dCut bs % 2 ^ (dB * dCut) = (poly * poly) % 2 ^ (dB * dCut) := by
  dsimp only
  let K := 2 ^ (dB * dCut)
  let l0 := ppVal dB bs.b0
  let l1 := ppVal dB bs.b1
  let l2 := ppVal dB bs.b2
  let l3 := ppVal dB bs.b3
  let l4 := ppVal dB bs.b4
  let l5 := ppVal dB bs.b5
  let l6 := ppVal dB bs.b6
  let H := l1 + l2 + l3 + l4 + l5 + l6
  unfold hiBandsGe at hhi
  simp only [Bool.and_eq_true_iff] at hhi
  obtain ⟨⟨⟨⟨⟨⟨hcut, hb1⟩, hb2⟩, hb3⟩, hb4⟩, hb5⟩, hb6⟩ := hhi
  obtain ⟨q1, hq1⟩ := dvd_band_val (dB := dB) hb1
  obtain ⟨q2, hq2⟩ := dvd_band_val (dB := dB) hb2
  obtain ⟨q3, hq3⟩ := dvd_band_val (dB := dB) hb3
  obtain ⟨q4, hq4⟩ := dvd_band_val (dB := dB) hb4
  obtain ⟨q5, hq5⟩ := dvd_band_val (dB := dB) hb5
  obtain ⟨q6, hq6⟩ := dvd_band_val (dB := dB) hb6
  have hH_dvd : 2 ^ (dB * bs.b1.d) ∣ H := by
    refine ⟨q1 + q2 + q3 + q4 + q5 + q6, ?_⟩
    dsimp only [H, l1, l2, l3, l4, l5, l6]; rw [hq1, hq2, hq3, hq4, hq5, hq6]
    simp only [Nat.mul_add]
  obtain ⟨qH, hqH⟩ := hH_dvd
  have hH2_dvd : K ∣ H * H := by
    have hle : dB * dCut ≤ dB * (2 * bs.b1.d) :=
      Nat.mul_le_mul_left dB (sy_ble_true hcut)
    have h2b : dB * (2 * bs.b1.d) = dB * bs.b1.d + dB * bs.b1.d := by
      rw [← Nat.mul_add, ← Nat.two_mul]
    have hpow2 : 2 ^ (dB * bs.b1.d) * 2 ^ (dB * bs.b1.d) =
        K * 2 ^ (dB * (2 * bs.b1.d) - dB * dCut) := by
      dsimp only [K]
      rw [← Nat.pow_add, ← Nat.pow_add]
      congr 1; omega
    refine ⟨2 ^ (dB * (2 * bs.b1.d) - dB * dCut) * (qH * qH), ?_⟩
    rw [hqH]
    have rearrange : (2 ^ (dB * bs.b1.d) * qH) * (2 ^ (dB * bs.b1.d) * qH) =
        (2 ^ (dB * bs.b1.d) * 2 ^ (dB * bs.b1.d)) * (qH * qH) := by
      simp only [Nat.mul_assoc, Nat.mul_left_comm]
    rw [rearrange, hpow2, Nat.mul_assoc]
  obtain ⟨qK, hqK⟩ := hH2_dvd
  have hpoly_eq : l0 + l1 + l2 + l3 + l4 + l5 + l6 = l0 + H := by dsimp only [H]; omega
  have hexp_sq : (l0 + H) * (l0 + H) =
      ((((((l0 * l0 + 2 * (l1 * l0)) + 2 * (l2 * l0)) + 2 * (l3 * l0)) + 2 * (l4 * l0)) +
        2 * (l5 * l0)) + 2 * (l6 * l0)) + H * H := by
    have h1 : (l0 + H) * (l0 + H) = l0 * l0 + 2 * (H * l0) + H * H := by
      calc (l0 + H) * (l0 + H)
          = (l0 + H) * l0 + (l0 + H) * H := Nat.mul_add _ _ _
        _ = (l0 * l0 + H * l0) + (l0 * H + H * H) := by rw [Nat.add_mul l0 H l0, Nat.add_mul l0 H H]
        _ = (l0 * l0 + H * l0) + (H * l0 + H * H) := by rw [Nat.mul_comm l0 H]
        _ = l0 * l0 + 2 * (H * l0) + H * H := by omega
    have h2 : H * l0 = l1 * l0 + l2 * l0 + l3 * l0 + l4 * l0 + l5 * l0 + l6 * l0 := by
      dsimp only [H]; simp only [Nat.add_mul]
    rw [h1, h2]; omega
  rw [hpoly_eq, hexp_sq, hqK, Nat.add_mul_mod_self_left]
  unfold crossSq7; dsimp only
  have hsq0 : Nat.land (Nat.mul l0 l0) (Nat.sub (Nat.shiftLeft 1 (Nat.mul dB dCut)) 1) % K = (l0 * l0) % K := by
    rw [land_mod]; exact Nat.mod_mod (l0 * l0) K
  have hc1 := crossTerm_mod_eq dB dCut l0 bs.b1
  have hc2 := crossTerm_mod_eq dB dCut l0 bs.b2
  have hc3 := crossTerm_mod_eq dB dCut l0 bs.b3
  have hc4 := crossTerm_mod_eq dB dCut l0 bs.b4
  have hc5 := crossTerm_mod_eq dB dCut l0 bs.b5
  have hc6 := crossTerm_mod_eq dB dCut l0 bs.b6
  change ((Nat.land (l0 * l0) (Nat.sub (Nat.shiftLeft 1 (Nat.mul dB dCut)) 1) + crossTerm dB dCut l0 bs.b1 +
      (crossTerm dB dCut l0 bs.b2 + crossTerm dB dCut l0 bs.b3)) +
      (crossTerm dB dCut l0 bs.b4 + crossTerm dB dCut l0 bs.b5 + crossTerm dB dCut l0 bs.b6)) % K = _
  have hlin (a0 a1 a2 a3 a4 a5 a6 : Nat) :
      ((a0 + a1 + (a2 + a3)) + (a4 + a5 + a6)) = ((((((a0 + a1) + a2) + a3) + a4) + a5) + a6) := by omega
  rw [hlin]
  have hadd_mod_eq {x1 y1 x2 y2 : Nat} (hx : x1 % K = y1 % K) (hy : x2 % K = y2 % K) :
      (x1 + x2) % K = (y1 + y2) % K := by
    rw [Nat.add_mod x1 x2 K, hx, hy, ← Nat.add_mod]
  exact hadd_mod_eq (hadd_mod_eq (hadd_mod_eq (hadd_mod_eq (hadd_mod_eq (hadd_mod_eq hsq0 hc1) hc2) hc3) hc4) hc5) hc6
private theorem polySq_mod {α : Sort u}
    {sp : SYSpec} (hqp : 0 < sp.qp)
    (w10 w11 w12 w50 w51 w52 dCut : Nat)
    (bs : Bands7)
    (hbs : bs = bB7F (mkPreO w10 w11 w12 w50 w51 w52) sp
      (Nat.mul sySlotW sp.K) (Nat.shiftLeft 1 sp.shiftK) (Nat.sub (Nat.shiftLeft 1 sp.shiftK) 1)
      (Nat.sub (Nat.shiftLeft 1 (Nat.mul 10 sp.qp)) 1)
      (repK (Nat.sub 48 sp.shiftK) 1023 (Nat.mul sySlotW sp.K))
      (repK (Nat.sub 47 sp.shiftK) 1023 (Nat.mul sySlotW sp.K)))
    (hhi : hiBandsGe dCut bs = true)
    (body : Nat → Nat → Nat → Nat → Nat → α)
    (hbody : ∀ sq, crossSq7 (Nat.mul sySlotW sp.K) dCut bs % 2 ^ (Nat.mul sySlotW sp.K * dCut) =
        sq % 2 ^ (Nat.mul sySlotW sp.K * dCut) →
      body (Nat.mul sySlotW sp.K) (syPw sp.shiftK sp.hiSh)
        (Nat.sub (Nat.shiftLeft 1 (Nat.mul sySlotW sp.K)) 1)
        (Nat.mul (Nat.sub (Nat.shiftLeft 1 (Nat.mul sySlotW sp.K)) 1) (Nat.sub (Nat.shiftLeft 1 (Nat.mul sySlotW sp.K)) 1))
        (crossSq7 (Nat.mul sySlotW sp.K) dCut bs) =
      body (Nat.mul sySlotW sp.K) (syPw sp.shiftK sp.hiSh)
        (Nat.sub (Nat.shiftLeft 1 (Nat.mul sySlotW sp.K)) 1)
        (Nat.mul (Nat.sub (Nat.shiftLeft 1 (Nat.mul sySlotW sp.K)) 1) (Nat.sub (Nat.shiftLeft 1 (Nat.mul sySlotW sp.K)) 1))
        sq) :
    body (Nat.mul sySlotW sp.K) (syPw sp.shiftK sp.hiSh)
      (Nat.sub (Nat.shiftLeft 1 (Nat.mul sySlotW sp.K)) 1)
      (Nat.mul (Nat.sub (Nat.shiftLeft 1 (Nat.mul sySlotW sp.K)) 1) (Nat.sub (Nat.shiftLeft 1 (Nat.mul sySlotW sp.K)) 1))
      (crossSq7 (Nat.mul sySlotW sp.K) dCut bs) =
    withSYPolySq sp w10 w11 w12 w50 w51 w52 body := by
  unfold withSYPolySq; dsimp only; simp only [fNat_eq]
  let dB := Nat.mul sySlotW sp.K
  let stride := Nat.shiftLeft 1 sp.shiftK
  let sMsk := Nat.sub stride 1
  let lQ10 := Nat.sub (Nat.shiftLeft 1 (Nat.mul 10 sp.qp)) 1
  let maskOct := repK (Nat.sub 48 sp.shiftK) 1023 dB
  let maskHi := repK (Nat.sub 47 sp.shiftK) 1023 dB
  have hlQ : lQ10 = 2 ^ (10 * sp.qp) - 1 := sy_mask_eq (10 * sp.qp)
  have hb012_val := buildBands012Fast_val hqp hlQ w10 w11 w12 w50 w51 w52 dB stride sMsk maskOct
  dsimp only at hb012_val
  let pre := mkPreO w10 w11 w12 w50 w51 w52
  have h_all : ∃ dAll pAll,
      (buildSY0to64k sp dB stride sMsk lQ10 maskOct w10 w50 fun d012 p012 =>
       v4_buildOctaveBothPre spread10_256 8 256 sp dB stride sMsk lQ10 maskOct 8 65536
         (Nat.land (Nat.shiftRight w10 65536) (Nat.sub (Nat.shiftLeft 1 65536) 1))
         (Nat.land (Nat.shiftRight w50 65536) (Nat.sub (Nat.shiftLeft 1 65536) 1)) fun d3 p3 =>
       v4_buildOctaveBothPre v4_spread10_512 9 512 sp dB stride sMsk lQ10 maskOct 8 131072
         (Nat.shiftRight w10 131072) (Nat.shiftRight w50 131072) fun d4 p4 =>
       v4_buildOctaveBothPre v4_spread10_1024 10 1024 sp dB stride sMsk lQ10 maskOct 8 262144 w11 w51 fun d5 p5 =>
       v4_buildOctaveBothPre v4_spread10_2048 11 2048 sp dB stride sMsk lQ10 maskHi 7 524288 w12 w52 fun d6 p6 =>
       mergePolyB dB d012 p012 d3 p3 fun dc pc =>
       mergePolyB dB dc pc d4 p4 fun dd pd =>
       mergePolyB dB d5 p5 d6 p6 fun de pe =>
       mergePolyB dB dd pd de pe fun dOut pOut =>
       body dB (syPw sp.shiftK sp.hiSh) (Nat.sub (Nat.shiftLeft 1 dB) 1)
         (Nat.mul (Nat.sub (Nat.shiftLeft 1 dB) 1) (Nat.sub (Nat.shiftLeft 1 dB) 1))
         (Nat.mul (Nat.shiftLeft pOut (Nat.mul dB dOut)) (Nat.shiftLeft pOut (Nat.mul dB dOut)))) =
      body dB (syPw sp.shiftK sp.hiSh) (Nat.sub (Nat.shiftLeft 1 dB) 1)
        (Nat.mul (Nat.sub (Nat.shiftLeft 1 dB) 1) (Nat.sub (Nat.shiftLeft 1 dB) 1))
        (Nat.mul (Nat.shiftLeft pAll (Nat.mul dB dAll)) (Nat.shiftLeft pAll (Nat.mul dB dAll))) ∧
      Nat.shiftLeft pAll (Nat.mul dB dAll) =
        ppVal dB bs.b0 + ppVal dB bs.b1 + ppVal dB bs.b2 +
        ppVal dB bs.b3 + ppVal dB bs.b4 + ppVal dB bs.b5 +
        ppVal dB bs.b6 := by
    have h0to64 : ∃ r012 : PolyPair,
        (∀ (β : Sort u) (k : Nat → Nat → β),
          buildSY0to64k sp dB stride sMsk lQ10 maskOct w10 w50 k = k r012.d r012.p) ∧
        ppVal dB r012 =
          ppVal dB (bB012F pre sp dB stride sMsk lQ10 maskOct).1 +
          ppVal dB (bB012F pre sp dB stride sMsk lQ10 maskOct).2.1 +
          ppVal dB (bB012F pre sp dB stride sMsk lQ10 maskOct).2.2 := by
      unfold buildSY0to64k
      cases hc32 : Nat.beq sp.shiftK 32 with
      | true =>
        refine ⟨mrgPP dB
          (bPolySmF sp.q dB sp.shiftK sMsk sp.offset sp.cBitTbl 1 8 0 (Nat.land w10 (Nat.sub (Nat.shiftLeft 1 65536) 1)))
          (bPolySmF sp.q dB sp.shiftK sMsk sp.offset sp.cBitTbl 5 8 0 (Nat.land w50 (Nat.sub (Nat.shiftLeft 1 65536) 1))), ?_, ?_⟩
        · intro β k; dsimp only; rw [v4_buildPolySmallFast_cps, v4_buildPolySmallFast_cps, mergePolyPair_cps]
        · have h := hb012_val; unfold buildSY0to64k at h; rw [hc32] at h; dsimp only at h
          rw [v4_buildPolySmallFast_cps, v4_buildPolySmallFast_cps, mergePolyPair_cps] at h; exact h
      | false =>
        cases hc33 : Nat.beq sp.shiftK 33 with
        | true =>
          refine ⟨mrgPP dB
            (mrgPP dB
              (bPolySmF sp.q dB sp.shiftK sMsk sp.offset sp.cBitTbl 1 7 0 (Nat.land w10 (Nat.sub (Nat.shiftLeft 1 32768) 1)))
              (bPolySmF sp.q dB sp.shiftK sMsk sp.offset sp.cBitTbl 5 7 0 (Nat.land w50 (Nat.sub (Nat.shiftLeft 1 32768) 1))))
            (evOctPreF 128 sp dB stride sMsk lQ10 maskOct pre.t2_1 pre.t2_5), ?_, ?_⟩
          · intro β k; dsimp only
            rw [v4_buildPolySmallFast_cps, v4_buildPolySmallFast_cps, mergePolyPair_cps,
                evalOctaveBothPreFast_cps hqp hlQ, mergePolyPair_cps]; rfl
          · have h := hb012_val; unfold buildSY0to64k at h; rw [hc32, hc33] at h; dsimp only at h
            rw [v4_buildPolySmallFast_cps, v4_buildPolySmallFast_cps, mergePolyPair_cps,
                evalOctaveBothPreFast_cps hqp hlQ, mergePolyPair_cps] at h; exact h
        | false =>
          refine ⟨mrgPP dB
            (mrgPP dB
              (mrgPP dB
                (bPolySmF sp.q dB sp.shiftK sMsk sp.offset sp.cBitTbl 1 6 0 (Nat.land w10 (Nat.sub (Nat.shiftLeft 1 16384) 1)))
                (bPolySmF sp.q dB sp.shiftK sMsk sp.offset sp.cBitTbl 5 6 0 (Nat.land w50 (Nat.sub (Nat.shiftLeft 1 16384) 1))))
              (evOctPreF 64 sp dB stride sMsk lQ10 maskOct pre.t1_1 pre.t1_5))
            (evOctPreF 128 sp dB stride sMsk lQ10 maskOct pre.t2_1 pre.t2_5), ?_, ?_⟩
          · intro β k; dsimp only
            rw [v4_buildPolySmallFast_cps, v4_buildPolySmallFast_cps, mergePolyPair_cps,
                evalOctaveBothPreFast_cps hqp hlQ, evalOctaveBothPreFast_cps hqp hlQ,
                mergePolyPair_cps, mergePolyPair_cps]; rfl
          · have h := hb012_val; unfold buildSY0to64k at h; rw [hc32, hc33] at h; dsimp only at h
            rw [v4_buildPolySmallFast_cps, v4_buildPolySmallFast_cps, mergePolyPair_cps,
                evalOctaveBothPreFast_cps hqp hlQ, evalOctaveBothPreFast_cps hqp hlQ,
                mergePolyPair_cps, mergePolyPair_cps] at h; exact h
    obtain ⟨r012, hr012_cps, hr012_val⟩ := h0to64
    rw [hr012_cps]
    rw [evalOctaveBothPreFast_cps hqp hlQ spread10_256 8 256,
        evalOctaveBothPreFast_cps hqp hlQ v4_spread10_512 9 512,
        evalOctaveBothPreFast_cps hqp hlQ v4_spread10_1024 10 1024,
        evalOctaveBothPreFast_cps hqp hlQ v4_spread10_2048 11 2048]
    dsimp only
    rw [mergePolyPair_cps, mergePolyPair_cps, mergePolyPair_cps, mergePolyPair_cps]
    refine ⟨_, _, rfl, ?_⟩
    change ppVal dB _ = _
    rw [mergePolyPair_val, mergePolyPair_val, mergePolyPair_val, mergePolyPair_val, hr012_val, hbs]
    dsimp only [pre, dB, stride, sMsk, lQ10, maskOct, maskHi]
    unfold bB7F mkPreO; dsimp only; omega
  obtain ⟨dAll, pAll, heval, hsum⟩ := h_all
  rw [heval]
  apply hbody
  change crossSq7 dB dCut bs % 2 ^ (dB * dCut) =
    (Nat.shiftLeft pAll (Nat.mul dB dAll) * Nat.shiftLeft pAll (Nat.mul dB dAll)) % 2 ^ (dB * dCut)
  rw [hsum]
  exact crossSq7_mod_eq hhi
private theorem advanceLoGridFast_cps {α : Sort u}
    (h64Phi u64Phi maxJ : Nat) (nextFn cutFn cutFnOrig needFn needFnOrig : Nat → Nat)
    (hcut : ∀ j, cutFn j = cutFnOrig j) (hneed : ∀ j, needFn j = needFnOrig j)
    (curD rawLo fuel j maxNeed : Nat) (k : Nat → Nat → Bool → α) :
    advanceLoGrid h64Phi u64Phi maxJ nextFn cutFnOrig needFnOrig curD rawLo fuel j maxNeed k =
      let r := advLoGF h64Phi u64Phi maxJ nextFn cutFn needFn curD rawLo fuel j maxNeed
      k r.j r.cut r.ok := by
  have hc_eq : cutFn = cutFnOrig := funext hcut
  have hn_eq : needFn = needFnOrig := funext hneed
  subst hc_eq hn_eq
  induction fuel generalizing j maxNeed with
  | zero =>
    have hL : advanceLoGrid h64Phi u64Phi maxJ nextFn cutFn needFn curD rawLo 0 j maxNeed k =
        (forceSmall (cutFn j) fun c =>
         let ok := Nat.blt maxNeed (Nat.shiftLeft 1 63) && simdLe64 h64Phi (Nat.mul maxNeed u64Phi) rawLo
         k j c ok) := rfl
    have hR : advLoGF h64Phi u64Phi maxJ nextFn cutFn needFn curD rawLo 0 j maxNeed =
        AdvRes.mk j (cutFn j) (Nat.blt maxNeed (Nat.shiftLeft 1 63) && simdLe64 h64Phi (Nat.mul maxNeed u64Phi) rawLo) := rfl
    rw [hL, hR]; simp only [fSm_eq]
  | succ fuel ih =>
    have hL : advanceLoGrid h64Phi u64Phi maxJ nextFn cutFn needFn curD rawLo (fuel + 1) j maxNeed k =
        (forceSmall (maxFast maxNeed (needFn j)) fun maxNeed' =>
         forceSmall (nextFn j) fun j1 =>
         Bool.rec
           (let ok := Nat.blt maxNeed' (Nat.shiftLeft 1 63) && simdLe64 h64Phi (Nat.mul maxNeed' u64Phi) rawLo
            k j1 0 ok)
           (forceSmall (cutFn j1) fun cut1 =>
            Bool.rec
              (let ok := Nat.blt maxNeed' (Nat.shiftLeft 1 63) && simdLe64 h64Phi (Nat.mul maxNeed' u64Phi) rawLo
               k j1 cut1 ok)
              (brk (advanceLoGrid h64Phi u64Phi maxJ nextFn cutFn needFn curD rawLo fuel j1 maxNeed' k))
              (Nat.beq cut1 curD))
           (Nat.ble j1 maxJ)) := rfl
    have hR : advLoGF h64Phi u64Phi maxJ nextFn cutFn needFn curD rawLo (fuel + 1) j maxNeed =
        (let maxNeed' := maxFast maxNeed (needFn j)
         let j1 := nextFn j
         Bool.rec
           (AdvRes.mk j1 0 (Nat.blt maxNeed' (Nat.shiftLeft 1 63) && simdLe64 h64Phi (Nat.mul maxNeed' u64Phi) rawLo))
           (let cut1 := cutFn j1
            Bool.rec
              (AdvRes.mk j1 cut1 (Nat.blt maxNeed' (Nat.shiftLeft 1 63) && simdLe64 h64Phi (Nat.mul maxNeed' u64Phi) rawLo))
              (advLoGF h64Phi u64Phi maxJ nextFn cutFn needFn curD rawLo fuel j1 maxNeed')
              (Nat.beq cut1 curD))
           (Nat.ble j1 maxJ)) := rfl
    rw [hL, hR]; dsimp only [brk]; simp only [fSm_eq]
    cases Nat.ble (nextFn j) maxJ with
    | false => rfl
    | true =>
      dsimp only
      cases Nat.beq (cutFn (nextFn j)) curD with
      | false => rfl
      | true =>
        dsimp only
        exact ih (nextFn j) _
private theorem advanceHiGridFast_cps {α : Sort u}
    (h64Phi u64Phi maxJ : Nat) (nextFn cutFn cutFnOrig allowFn allowFnOrig : Nat → Nat)
    (hcut : ∀ j, cutFn j = cutFnOrig j) (hallow : ∀ j, allowFn j = allowFnOrig j)
    (curD rawHi fuel j minAllow : Nat) (all63 : Bool) (k : Nat → Nat → Bool → α) :
    advanceHiGrid h64Phi u64Phi maxJ nextFn cutFnOrig allowFnOrig curD rawHi fuel j minAllow all63 k =
      let r := advHiGF h64Phi u64Phi maxJ nextFn cutFn allowFn curD rawHi fuel j minAllow all63
      k r.j r.cut r.ok := by
  have hc_eq : cutFn = cutFnOrig := funext hcut
  have ha_eq : allowFn = allowFnOrig := funext hallow
  subst hc_eq ha_eq
  induction fuel generalizing j minAllow all63 with
  | zero =>
    have hL : advanceHiGrid h64Phi u64Phi maxJ nextFn cutFn allowFn curD rawHi 0 j minAllow all63 k =
        (forceSmall (cutFn j) fun c =>
         let ok := all63 && simdLe64 h64Phi rawHi (Nat.mul minAllow u64Phi)
         k j c ok) := rfl
    have hR : advHiGF h64Phi u64Phi maxJ nextFn cutFn allowFn curD rawHi 0 j minAllow all63 =
        AdvRes.mk j (cutFn j) (all63 && simdLe64 h64Phi rawHi (Nat.mul minAllow u64Phi)) := rfl
    rw [hL, hR]; simp only [fSm_eq]
  | succ fuel ih =>
    have hL : advanceHiGrid h64Phi u64Phi maxJ nextFn cutFn allowFn curD rawHi (fuel + 1) j minAllow all63 k =
        (forceSmall (allowFn j) fun alw =>
         let all63' := all63 && Nat.blt alw (Nat.shiftLeft 1 63)
         forceSmall (minFast minAllow alw) fun minAllow' =>
         forceSmall (nextFn j) fun j1 =>
         Bool.rec
           (let ok := all63' && simdLe64 h64Phi rawHi (Nat.mul minAllow' u64Phi)
            k j1 0 ok)
           (forceSmall (cutFn j1) fun cut1 =>
            Bool.rec
              (let ok := all63' && simdLe64 h64Phi rawHi (Nat.mul minAllow' u64Phi)
               k j1 cut1 ok)
              (brk (advanceHiGrid h64Phi u64Phi maxJ nextFn cutFn allowFn curD rawHi fuel j1 minAllow' all63' k))
              (Nat.beq cut1 curD))
           (Nat.ble j1 maxJ)) := rfl
    have hR : advHiGF h64Phi u64Phi maxJ nextFn cutFn allowFn curD rawHi (fuel + 1) j minAllow all63 =
        (let alw := allowFn j
         let all63' := all63 && Nat.blt alw (Nat.shiftLeft 1 63)
         let minAllow' := minFast minAllow alw
         let j1 := nextFn j
         Bool.rec
           (AdvRes.mk j1 0 (all63' && simdLe64 h64Phi rawHi (Nat.mul minAllow' u64Phi)))
           (let cut1 := cutFn j1
            Bool.rec
              (AdvRes.mk j1 cut1 (all63' && simdLe64 h64Phi rawHi (Nat.mul minAllow' u64Phi)))
              (advHiGF h64Phi u64Phi maxJ nextFn cutFn allowFn curD rawHi fuel j1 minAllow' all63')
              (Nat.beq cut1 curD))
           (Nat.ble j1 maxJ)) := rfl
    rw [hL, hR]; dsimp only [brk]; simp only [fSm_eq]
    cases Nat.ble (nextFn j) maxJ with
    | false => rfl
    | true =>
      dsimp only
      cases Nat.beq (cutFn (nextFn j)) curD with
      | false => rfl
      | true =>
        dsimp only
        exact ih (nextFn j) _ _
private theorem mod_pow2_le {x m n : Nat} (h : m ≤ n) : (x % 2 ^ n) % 2 ^ m = x % 2 ^ m := by
  have hdvd : 2 ^ m ∣ 2 ^ n := ⟨2 ^ (n - m), by rw [← Nat.pow_add, show m + (n - m) = n by omega]⟩
  exact Nat.mod_mod_of_dvd x hdvd
private theorem div_of_mod_mul {x a c : Nat} (ha : 0 < a) : (x % (a * c)) / a = (x / a) % c := by
  by_cases hc : c = 0
  · subst hc; simp
  · have hc_pos : 0 < c := by omega
    have hx : (x % a + a * ((x / a) % c)) + (a * c) * ((x / a) / c) = x := by
      calc (x % a + a * ((x / a) % c)) + (a * c) * ((x / a) / c)
          = x % a + a * ((x / a) % c + c * ((x / a) / c)) := by
            rw [Nat.mul_add a, ← Nat.mul_assoc a c, Nat.add_assoc]
        _ = x % a + a * (x / a) := by rw [Nat.mod_add_div (x / a) c]
        _ = x := Nat.mod_add_div x a
    have hlt_a : x % a < a := Nat.mod_lt x ha
    have hlt_c : (x / a) % c ≤ c - 1 := by have := Nat.mod_lt (x / a) hc_pos; omega
    have hmul_le : a * ((x / a) % c) ≤ a * (c - 1) := Nat.mul_le_mul_left a hlt_c
    have hac : a + a * (c - 1) = a * c := by
      have h1 : 1 + (c - 1) = c := by omega
      calc a + a * (c - 1) = a * 1 + a * (c - 1) := by rw [Nat.mul_one]
        _ = a * (1 + (c - 1)) := (Nat.mul_add a 1 (c - 1)).symm
        _ = a * c := by rw [h1]
    have hlt_ac : x % a + a * ((x / a) % c) < a * c := by omega
    have hmod_ac : x % (a * c) = x % a + a * ((x / a) % c) := by
      calc x % (a * c)
          = ((x % a + a * ((x / a) % c)) + (a * c) * ((x / a) / c)) % (a * c) := by rw [hx]
        _ = x % a + a * ((x / a) % c) := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt_ac]
    rw [hmod_ac, Nat.add_mul_div_left _ _ ha, Nat.div_eq_of_lt hlt_a, Nat.zero_add]
private def scanOrigG {α : Sort u} (sp : SYSpec) (pw dB maxJ tO : Nat)
    (advLoOrig advHiOrig : Nat → Nat → Nat → (Nat → Nat → Bool → α) → α) :
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → (Nat → Nat → Nat → Nat → Nat → Nat → Bool → α) → α :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → (Nat → Nat → Nat → Nat → Nat → Nat → Bool → α) → α)
    (fun curD slice cntV degV jLo loCut jHi hiCut k =>
      forceNat (Bool.rec (Nat.add cntV slice) cntV (Nat.beq slice 0)) fun cntV' =>
      forceNat (Bool.rec (Nat.add degV (Nat.mul slice curD)) degV (Nat.beq slice 0)) fun degV' =>
      let needLo := Nat.ble jLo maxJ && Nat.beq loCut curD
      let needHi := Nat.ble jHi maxJ && Nat.beq hiCut curD
      Bool.rec (k cntV' degV' jLo loCut jHi hiCut true)
        (forceNat (fold3D64 sp.m0 sp.m1 sp.m2 cntV') fun cF =>
         forceNat (fold3D64 sp.m0 sp.m1 sp.m2 degV') fun dF =>
         forceNat (Nat.add (Nat.mul tO cF) dF) fun rawLo =>
         Bool.rec
           (forceNat (Nat.add (Nat.shiftLeft rawLo sp.hiSh) (Nat.mul pw cF)) fun rawHi =>
            advHiOrig curD rawHi jHi fun jHi' hiCut' okHi => k cntV' degV' jLo loCut jHi' hiCut' okHi)
           (advLoOrig curD rawLo jLo fun jLo' loCut' okLo =>
             Bool.rec (k cntV' degV' jLo' loCut' jHi hiCut false)
               (Bool.rec (k cntV' degV' jLo' loCut' jHi hiCut true)
                 (forceNat (Nat.add (Nat.shiftLeft rawLo sp.hiSh) (Nat.mul pw cF)) fun rawHi =>
                  advHiOrig curD rawHi jHi fun jHi' hiCut' okHi => k cntV' degV' jLo' loCut' jHi' hiCut' okHi)
                 needHi) okLo) needLo) (needLo || needHi))
    (fun d ih curD chunk cntV degV jLo loCut jHi hiCut k =>
      let half := Nat.shiftLeft 1 d
      let hBits := Nat.mul dB half
      forceNat (Nat.land chunk (Nat.sub (Nat.shiftLeft 1 hBits) 1)) fun loChunk =>
      forceNat (Nat.shiftRight chunk hBits) fun hiChunk =>
      brk (ih curD loChunk cntV degV jLo loCut jHi hiCut fun cnt1 deg1 jLo1 loCut1 jHi1 hiCut1 ok1 =>
        Bool.rec (k cnt1 deg1 jLo1 loCut1 jHi1 hiCut1 false)
          (Bool.rec (brk (ih (Nat.add curD half) hiChunk cnt1 deg1 jLo1 loCut1 jHi1 hiCut1 k))
            (k cnt1 deg1 jLo1 loCut1 jHi1 hiCut1 true) (Nat.blt maxJ jLo1 && Nat.blt maxJ jHi1)) ok1))
private theorem tailScanOrigGen_succ {α : Sort u}
    (sp : SYSpec) (pw dB maxJ tO : Nat)
    (advLoOrig advHiOrig : Nat → Nat → Nat → (Nat → Nat → Bool → α) → α)
    (d curD chunk cntV degV jLo loCut jHi hiCut : Nat)
    (k : Nat → Nat → Nat → Nat → Nat → Nat → Bool → α) :
    scanOrigG sp pw dB maxJ tO advLoOrig advHiOrig (d + 1) curD chunk cntV degV jLo loCut jHi hiCut k =
      scanOrigG sp pw dB maxJ tO advLoOrig advHiOrig d curD
        (Nat.land chunk (Nat.sub (Nat.shiftLeft 1 (Nat.mul dB (Nat.shiftLeft 1 d))) 1))
        cntV degV jLo loCut jHi hiCut
        (fun cnt1 deg1 jLo1 loCut1 jHi1 hiCut1 ok1 =>
          Bool.rec (k cnt1 deg1 jLo1 loCut1 jHi1 hiCut1 false)
            (Bool.rec
              (scanOrigG sp pw dB maxJ tO advLoOrig advHiOrig d
                (Nat.add curD (Nat.shiftLeft 1 d))
                (Nat.shiftRight chunk (Nat.mul dB (Nat.shiftLeft 1 d)))
                cnt1 deg1 jLo1 loCut1 jHi1 hiCut1 k)
              (k cnt1 deg1 jLo1 loCut1 jHi1 hiCut1 true)
              (Nat.blt maxJ jLo1 && Nat.blt maxJ jHi1))
            ok1) := by
  have hraw : scanOrigG sp pw dB maxJ tO advLoOrig advHiOrig (d + 1) curD chunk cntV degV jLo loCut jHi hiCut k =
      let half := Nat.shiftLeft 1 d
      let hBits := Nat.mul dB half
      forceNat (Nat.land chunk (Nat.sub (Nat.shiftLeft 1 hBits) 1)) fun loChunk =>
      forceNat (Nat.shiftRight chunk hBits) fun hiChunk =>
      brk (scanOrigG sp pw dB maxJ tO advLoOrig advHiOrig d curD loChunk cntV degV jLo loCut jHi hiCut fun cnt1 deg1 jLo1 loCut1 jHi1 hiCut1 ok1 =>
        Bool.rec (k cnt1 deg1 jLo1 loCut1 jHi1 hiCut1 false)
          (Bool.rec (brk (scanOrigG sp pw dB maxJ tO advLoOrig advHiOrig d (Nat.add curD half) hiChunk cnt1 deg1 jLo1 loCut1 jHi1 hiCut1 k))
            (k cnt1 deg1 jLo1 loCut1 jHi1 hiCut1 true) (Nat.blt maxJ jLo1 && Nat.blt maxJ jHi1)) ok1) := rfl
  rw [hraw]; dsimp only [brk]; simp only [fNat_eq]
private theorem tailScanGridFast_succ
    (sp : SYSpec) (pw dB maxJ tO dCut : Nat)
    (advLo advHi : Nat → Nat → Nat → AdvRes)
    (d curD chunk : Nat) (st : ScanSt) :
    scanGridF sp pw dB maxJ tO dCut advLo advHi (d + 1) curD chunk st =
      let half := Nat.shiftLeft 1 d
      Bool.rec
        (let s1 := scanGridF sp pw dB maxJ tO dCut advLo advHi d curD chunk st
         Bool.rec
           (ScanSt.mk s1.cntV s1.degV s1.jLo s1.loCut s1.jHi s1.hiCut false)
           (Bool.rec
             (ScanSt.mk s1.cntV s1.degV s1.jLo s1.loCut s1.jHi s1.hiCut false)
             (ScanSt.mk s1.cntV s1.degV s1.jLo s1.loCut s1.jHi s1.hiCut true)
             (Nat.blt maxJ s1.jLo && Nat.blt maxJ s1.jHi))
           s1.ok)
        (let hBits := Nat.mul dB half
         let loChunk := Nat.land chunk (Nat.sub (Nat.shiftLeft 1 hBits) 1)
         let hiChunk := Nat.shiftRight chunk hBits
         let s1 := scanGridF sp pw dB maxJ tO dCut advLo advHi d curD loChunk st
         Bool.rec
           (ScanSt.mk s1.cntV s1.degV s1.jLo s1.loCut s1.jHi s1.hiCut false)
           (Bool.rec
             (scanGridF sp pw dB maxJ tO dCut advLo advHi d (Nat.add curD half) hiChunk s1)
             (ScanSt.mk s1.cntV s1.degV s1.jLo s1.loCut s1.jHi s1.hiCut true)
             (Nat.blt maxJ s1.jLo && Nat.blt maxJ s1.jHi))
           s1.ok)
        (Nat.blt (Nat.add curD half) dCut) := rfl
private theorem scanGridF_gen {α : Sort u}
    (sp : SYSpec) (pw dB maxJ tO dCut : Nat)
    (advLo advHi : Nat → Nat → Nat → AdvRes)
    (advLoOrig advHiOrig : Nat → Nat → Nat → (Nat → Nat → Bool → α) → α)
    (hlo_cps : ∀ curD rawLo jLo (k' : Nat → Nat → Bool → α),
      advLoOrig curD rawLo jLo k' = k' (advLo curD rawLo jLo).j (advLo curD rawLo jLo).cut (advLo curD rawLo jLo).ok)
    (hhi_cps : ∀ curD rawHi jHi (k' : Nat → Nat → Bool → α),
      advHiOrig curD rawHi jHi k' = k' (advHi curD rawHi jHi).j (advHi curD rawHi jHi).cut (advHi curD rawHi jHi).ok)
    (d curD chO chF : Nat) (st : ScanSt)
    (hlt : curD < dCut) (hbound : chO < 2 ^ (dB * 2 ^ d))
    (hmod : chF = chO % 2 ^ (dB * (dCut - curD)))
    (hok : (scanGridF sp pw dB maxJ tO dCut advLo advHi d curD chF st).ok = true)
    (k : Nat → Nat → Nat → Nat → Nat → Nat → Bool → α) :
    scanOrigG sp pw dB maxJ tO advLoOrig advHiOrig d curD chO
      st.cntV st.degV st.jLo st.loCut st.jHi st.hiCut k =
    let s := scanGridF sp pw dB maxJ tO dCut advLo advHi d curD chF st
    k s.cntV s.degV s.jLo s.loCut s.jHi s.hiCut true := by
  induction d generalizing curD chO chF st k with
  | zero =>
    have hcf : chF = chO := by
      rw [hmod, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hbound (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left dB (by omega))))]
    subst hcf
    have hG0 : scanGridF sp pw dB maxJ tO dCut advLo advHi 0 curD chF st =
        scanLeafF sp pw maxJ tO advLo advHi curD chF st := rfl
    have hO0 : scanOrigG sp pw dB maxJ tO advLoOrig advHiOrig 0 curD chF st.cntV st.degV st.jLo st.loCut st.jHi st.hiCut k =
        (forceNat (Bool.rec (Nat.add st.cntV chF) st.cntV (Nat.beq chF 0)) fun cntV' =>
         forceNat (Bool.rec (Nat.add st.degV (Nat.mul chF curD)) st.degV (Nat.beq chF 0)) fun degV' =>
         let needLo := Nat.ble st.jLo maxJ && Nat.beq st.loCut curD
         let needHi := Nat.ble st.jHi maxJ && Nat.beq st.hiCut curD
         Bool.rec (k cntV' degV' st.jLo st.loCut st.jHi st.hiCut true)
           (forceNat (fold3D64 sp.m0 sp.m1 sp.m2 cntV') fun cF =>
            forceNat (fold3D64 sp.m0 sp.m1 sp.m2 degV') fun dF =>
            forceNat (Nat.add (Nat.mul tO cF) dF) fun rawLo =>
            Bool.rec
              (forceNat (Nat.add (Nat.shiftLeft rawLo sp.hiSh) (Nat.mul pw cF)) fun rawHi =>
               advHiOrig curD rawHi st.jHi fun jHi' hiCut' okHi => k cntV' degV' st.jLo st.loCut jHi' hiCut' okHi)
              (advLoOrig curD rawLo st.jLo fun jLo' loCut' okLo =>
                Bool.rec (k cntV' degV' jLo' loCut' st.jHi st.hiCut false)
                  (Bool.rec (k cntV' degV' jLo' loCut' st.jHi st.hiCut true)
                    (forceNat (Nat.add (Nat.shiftLeft rawLo sp.hiSh) (Nat.mul pw cF)) fun rawHi =>
                     advHiOrig curD rawHi st.jHi fun jHi' hiCut' okHi => k cntV' degV' jLo' loCut' jHi' hiCut' okHi)
                    needHi) okLo) needLo) (needLo || needHi)) := rfl
    rw [hG0] at hok ⊢; rw [hO0]
    unfold scanLeafF at hok ⊢
    simp only [fNat_eq]
    cases hnl : (Nat.ble st.jLo maxJ && Nat.beq st.loCut curD) with
    | false =>
      rw [hnl] at hok; simp only [Bool.false_or] at hok ⊢
      cases hnh : (Nat.ble st.jHi maxJ && Nat.beq st.hiCut curD) with
      | false => rfl
      | true => rw [hnh] at hok; dsimp only at hok ⊢; rw [hhi_cps, hok]
    | true =>
      rw [hnl] at hok; simp only [Bool.true_or] at hok ⊢; rw [hlo_cps]
      cases hrl : (advLo curD _ st.jLo).ok with
      | false => rw [hrl] at hok; cases hok
      | true =>
        rw [hrl] at hok; dsimp only at hok ⊢
        cases hnh : (Nat.ble st.jHi maxJ && Nat.beq st.hiCut curD) with
        | false => rfl
        | true => rw [hnh] at hok; dsimp only at hok ⊢; rw [hhi_cps, hok]
  | succ d ih =>
    rw [tailScanGridFast_succ] at hok ⊢
    rw [tailScanOrigGen_succ]
    dsimp only at hok ⊢
    have hhalf_eq : Nat.shiftLeft 1 d = 2 ^ d := sy_shl1_eq d
    have hadd_half : Nat.add curD (Nat.shiftLeft 1 d) = curD + 2 ^ d := by
      change curD + Nat.shiftLeft 1 d = _; rw [hhalf_eq]
    have hhb_eq : Nat.mul dB (Nat.shiftLeft 1 d) = dB * 2 ^ d := by
      change dB * Nat.shiftLeft 1 d = _; rw [hhalf_eq]
    have hloOrig_mod : Nat.land chO (Nat.sub (Nat.shiftLeft 1 (Nat.mul dB (Nat.shiftLeft 1 d))) 1) =
        chO % 2 ^ (dB * 2 ^ d) := by
      rw [land_mod, hhb_eq]
    have hloOrig_lt : Nat.land chO (Nat.sub (Nat.shiftLeft 1 (Nat.mul dB (Nat.shiftLeft 1 d))) 1) <
        2 ^ (dB * 2 ^ d) := by
      rw [hloOrig_mod]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
    cases hcmp : Nat.blt (Nat.add curD (Nat.shiftLeft 1 d)) dCut with
    | false =>
      rw [hcmp] at hok; dsimp only at hok ⊢
      have hdle : dCut - curD ≤ 2 ^ d := by have := sy_blt_false hcmp; rw [hadd_half] at this; omega
      have hcf_lo : chF = Nat.land chO (Nat.sub (Nat.shiftLeft 1 (Nat.mul dB (Nat.shiftLeft 1 d))) 1) %
          2 ^ (dB * (dCut - curD)) := by
        rw [hloOrig_mod, mod_pow2_le (Nat.mul_le_mul_left dB hdle), hmod]
      cases hs1 : (scanGridF sp pw dB maxJ tO dCut advLo advHi d curD chF st).ok with
      | false => rw [hs1] at hok; cases hok
      | true =>
        rw [hs1] at hok; dsimp only at hok ⊢
        cases hdone : (Nat.blt maxJ (scanGridF sp pw dB maxJ tO dCut advLo advHi d curD chF st).jLo &&
            Nat.blt maxJ (scanGridF sp pw dB maxJ tO dCut advLo advHi d curD chF st).jHi) with
        | false => rw [hdone] at hok; cases hok
        | true =>
          dsimp only
          rw [ih curD _ chF st hlt hloOrig_lt hcf_lo hs1]
          dsimp only; rw [hdone]
    | true =>
      rw [hcmp] at hok; dsimp only at hok ⊢
      have hdge : 2 ^ d ≤ dCut - curD := by have := sy_blt_true hcmp; rw [hadd_half] at this; omega
      have hlo_eq : Nat.land chF (Nat.sub (Nat.shiftLeft 1 (Nat.mul dB (Nat.shiftLeft 1 d))) 1) =
          Nat.land chO (Nat.sub (Nat.shiftLeft 1 (Nat.mul dB (Nat.shiftLeft 1 d))) 1) := by
        rw [land_mod, land_mod, hhb_eq, hmod, mod_pow2_le (Nat.mul_le_mul_left dB hdge)]
      have hloFast_mod : Nat.land chF (Nat.sub (Nat.shiftLeft 1 (Nat.mul dB (Nat.shiftLeft 1 d))) 1) =
          Nat.land chO (Nat.sub (Nat.shiftLeft 1 (Nat.mul dB (Nat.shiftLeft 1 d))) 1) % 2 ^ (dB * (dCut - curD)) := by
        rw [hlo_eq, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hloOrig_lt (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left dB hdge)))]
      cases hs1 : (scanGridF sp pw dB maxJ tO dCut advLo advHi d curD
          (Nat.land chF (Nat.sub (Nat.shiftLeft 1 (Nat.mul dB (Nat.shiftLeft 1 d))) 1)) st).ok with
      | false => rw [hs1] at hok; cases hok
      | true =>
        rw [hs1] at hok; dsimp only at hok ⊢
        rw [ih curD _ _ st hlt hloOrig_lt hloFast_mod hs1]
        dsimp only
        cases hdone : (Nat.blt maxJ (scanGridF sp pw dB maxJ tO dCut advLo advHi d curD
            (Nat.land chF (Nat.sub (Nat.shiftLeft 1 (Nat.mul dB (Nat.shiftLeft 1 d))) 1)) st).jLo &&
            Nat.blt maxJ (scanGridF sp pw dB maxJ tO dCut advLo advHi d curD
            (Nat.land chF (Nat.sub (Nat.shiftLeft 1 (Nat.mul dB (Nat.shiftLeft 1 d))) 1)) st).jHi) with
        | true => rfl
        | false =>
          rw [hdone] at hok; dsimp only at hok ⊢
          have hhiOrig_lt : Nat.shiftRight chO (Nat.mul dB (Nat.shiftLeft 1 d)) < 2 ^ (dB * 2 ^ d) := by
            rw [sy_shr_div, hhb_eq]
            refine (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr ?_
            rw [← Nat.pow_add, show dB * 2 ^ d + dB * 2 ^ d = dB * 2 ^ (d + 1) by
              rw [Nat.pow_succ, ← Nat.mul_add]; congr 1; omega]
            exact hbound
          have hhiFast_mod : Nat.shiftRight chF (Nat.mul dB (Nat.shiftLeft 1 d)) =
              Nat.shiftRight chO (Nat.mul dB (Nat.shiftLeft 1 d)) % 2 ^ (dB * (dCut - Nat.add curD (Nat.shiftLeft 1 d))) := by
            rw [sy_shr_div, sy_shr_div, hhb_eq, hmod]
            have hsplit_pow : 2 ^ (dB * (dCut - curD)) =
                2 ^ (dB * 2 ^ d) * 2 ^ (dB * (dCut - Nat.add curD (Nat.shiftLeft 1 d))) := by
              rw [← Nat.pow_add, ← Nat.mul_add]; congr 2; rw [hadd_half]; omega
            rw [hsplit_pow]; exact div_of_mod_mul (Nat.two_pow_pos _)
          exact ih (Nat.add curD (Nat.shiftLeft 1 d)) _ _ _ (sy_blt_true hcmp) hhiOrig_lt hhiFast_mod hok k
private theorem scanB4_gen {α : Sort u} (sp : SYSpec) (b4 : SYBud4)
    (pw dB den shLo shHi tO tO2 d curD chunk cV dV jL lC jH hC : Nat)
    (k : Nat → Nat → Nat → Nat → Nat → Nat → Bool → α) :
    tailScanBud4F sp b4 pw dB den shLo shHi tO tO2 d curD chunk cV dV jL lC jH hC k =
    scanOrigG sp pw dB knotCount tO
      (fun cd rl jl k' => advanceLoBud4 sp b4 den shLo tO2 cd rl 256 jl 0 k')
      (fun cd rh jh k' => advanceHiBud4 sp b4 den shHi tO cd rh 256 jh (Nat.shiftLeft 1 63) true k')
      d curD chunk cV dV jL lC jH hC k := rfl
private theorem scanW_gen {α : Sort u} (sp : SYSpec) (w : SYWinSpec)
    (pw dB den shLo shHi stepX tO tO2 d curD chunk cV dV jL lC jH hC : Nat)
    (k : Nat → Nat → Nat → Nat → Nat → Nat → Bool → α) :
    tailScanWinF sp w pw dB den shLo shHi stepX tO tO2 d curD chunk cV dV jL lC jH hC k =
    scanOrigG sp pw dB w.jjEnd tO
      (fun cd rl jl k' => advanceLoMax sp w den shLo stepX tO2 cd rl 256 jl 0 k')
      (fun cd rh jh k' => advanceHiMin sp w den shHi stepX tO cd rh 256 jh (Nat.shiftLeft 1 63) true k')
      d curD chunk cV dV jL lC jH hC k := rfl
private theorem scanB4_snd (sp : SYSpec) (b4 : SYBud4)
    (pw dB den shLo shHi tO tO2 dCut : Nat) :
    let advLo (curD rawLo jLo : Nat) : AdvRes :=
      advLoGF sp.h64Phi sp.u64Phi knotCount nextGrid124
        (fun j => syLoCutFF sp.shiftK tO2 (knot j)) (loNeedB4F b4 den shLo) curD rawLo 256 jLo 0
    let advHi (curD rawHi jHi : Nat) : AdvRes :=
      advHiGF sp.h64Phi sp.u64Phi knotCount nextGrid124
        (fun j => syHiCutFF sp.shiftK tO (knot j)) (hiAlwB4F b4 den shHi) curD rawHi 256 jHi (Nat.shiftLeft 1 63) true
    ∀ (d curD chO chF : Nat) (st : ScanSt),
      curD < dCut → chO < 2 ^ (dB * 2 ^ d) → chF = chO % 2 ^ (dB * (dCut - curD)) →
      (scanGridF sp pw dB knotCount tO dCut advLo advHi d curD chF st).ok = true →
      ∀ {α : Sort u} (k : Nat → Nat → Nat → Nat → Nat → Nat → Bool → α),
        tailScanBud4F sp b4 pw dB den shLo shHi tO tO2 d curD chO st.cntV st.degV st.jLo st.loCut st.jHi st.hiCut k =
        let s := scanGridF sp pw dB knotCount tO dCut advLo advHi d curD chF st
        k s.cntV s.degV s.jLo s.loCut s.jHi s.hiCut true := by
  intro advLo advHi d curD cO cF st hlt hb hm hok α k
  rw [scanB4_gen]
  exact scanGridF_gen sp pw dB knotCount tO dCut advLo advHi _ _
    (fun cd rl jl k' => advanceLoGridFast_cps sp.h64Phi sp.u64Phi knotCount nextGrid124 _ _ _ _
      (fun j => syLoCutFastFast_eq sp.shiftK tO2 (knot j))
      (fun j => by unfold loNeedB4F syLoNeedBud4; dsimp only; rw [mNumFast_eq, bud4AtFast_eq]) cd rl 256 jl 0 k')
    (fun cd rh jh k' => advanceHiGridFast_cps sp.h64Phi sp.u64Phi knotCount nextGrid124 _ _ _ _
      (fun j => syHiCutFastFast_eq sp.shiftK tO (knot j))
      (fun j => by unfold hiAlwB4F syHiAllowBud4; dsimp only; rw [mNumFast_eq, bud4AtFast_eq]) cd rh 256 jh (Nat.shiftLeft 1 63) true k')
    d curD cO cF st hlt hb hm hok k
private theorem scanW_snd (sp : SYSpec) (w : SYWinSpec)
    (pw dB den shLo shHi stepX tO tO2 dCut : Nat) :
    let advLo (curD rawLo jLo : Nat) : AdvRes :=
      advLoGF sp.h64Phi sp.u64Phi w.jjEnd (fun j => Nat.add j w.kSup)
        (fun j => syLoCutFF sp.shiftK tO2 (Nat.add firstKnot (Nat.mul stepX j))) (loNeedWF w den shLo) curD rawLo 256 jLo 0
    let advHi (curD rawHi jHi : Nat) : AdvRes :=
      advHiGF sp.h64Phi sp.u64Phi w.jjEnd (fun j => Nat.add j w.kSup)
        (fun j => syHiCutFF sp.shiftK tO (Nat.add firstKnot (Nat.mul stepX j))) (hiAlwWF w den shHi) curD rawHi 256 jHi (Nat.shiftLeft 1 63) true
    ∀ (d curD chO chF : Nat) (st : ScanSt),
      curD < dCut → chO < 2 ^ (dB * 2 ^ d) → chF = chO % 2 ^ (dB * (dCut - curD)) →
      (scanGridF sp pw dB w.jjEnd tO dCut advLo advHi d curD chF st).ok = true →
      ∀ {α : Sort u} (k : Nat → Nat → Nat → Nat → Nat → Nat → Bool → α),
        tailScanWinF sp w pw dB den shLo shHi stepX tO tO2 d curD chO st.cntV st.degV st.jLo st.loCut st.jHi st.hiCut k =
        let s := scanGridF sp pw dB w.jjEnd tO dCut advLo advHi d curD chF st
        k s.cntV s.degV s.jLo s.loCut s.jHi s.hiCut true := by
  intro advLo advHi d curD cO cF st hlt hb hm hok α k
  rw [scanW_gen]
  exact scanGridF_gen sp pw dB w.jjEnd tO dCut advLo advHi _ _
    (fun cd rl jl k' => advanceLoGridFast_cps sp.h64Phi sp.u64Phi w.jjEnd _ _ _ _ _
      (fun j => syLoCutFastFast_eq sp.shiftK tO2 _)
      (fun j => by unfold loNeedWF syLoNeedWin; dsimp only; rw [mNumSubFast_eq, bud2PFast_eq]) cd rl 256 jl 0 k')
    (fun cd rh jh k' => advanceHiGridFast_cps sp.h64Phi sp.u64Phi w.jjEnd _ _ _ _ _
      (fun j => syHiCutFastFast_eq sp.shiftK tO _)
      (fun j => by unfold hiAlwWF syHiAllowWin; dsimp only; rw [mNumSubFast_eq, bud2PFast_eq]) cd rh 256 jh (Nat.shiftLeft 1 63) true k')
    d curD cO cF st hlt hb hm hok k
private theorem extract_tail_mod {dB dStart dCut depth sqTrunc sq : Nat}
    (h1 : dStart < dCut) (h2 : dCut ≤ dStart + 2 ^ depth)
    (hsq : sqTrunc % 2 ^ (dB * dCut) = sq % 2 ^ (dB * dCut)) :
    let frBits := Nat.mul dB dStart
    let acBits := Nat.mul dB (Nat.sub dCut dStart)
    let tailBits := Nat.mul dB (Nat.shiftLeft 1 depth)
    let tailOrig := Nat.land (Nat.shiftRight sq frBits) (Nat.sub (Nat.shiftLeft 1 tailBits) 1)
    let tailFast := Nat.land (Nat.shiftRight sqTrunc frBits) (Nat.sub (Nat.shiftLeft 1 acBits) 1)
    tailOrig < 2 ^ (dB * 2 ^ depth) ∧
    tailFast = tailOrig % 2 ^ (dB * (dCut - dStart)) := by
  dsimp only
  rw [land_mod, land_mod, sy_shr_div, sy_shr_div, sy_shl1_eq]
  have hlt : (sq / 2 ^ (Nat.mul dB dStart)) % 2 ^ (Nat.mul dB (2 ^ depth)) < 2 ^ (dB * 2 ^ depth) :=
    Nat.mod_lt _ (Nat.two_pow_pos _)
  refine ⟨hlt, ?_⟩
  change (sqTrunc / 2 ^ (dB * dStart)) % 2 ^ (dB * (dCut - dStart)) =
    ((sq / 2 ^ (dB * dStart)) % 2 ^ (dB * 2 ^ depth)) % 2 ^ (dB * (dCut - dStart))
  rw [mod_pow2_le (Nat.mul_le_mul_left dB (by omega))]
  have hpow : 2 ^ (dB * dCut) = 2 ^ (dB * dStart) * 2 ^ (dB * (dCut - dStart)) := by
    rw [← Nat.pow_add, ← Nat.mul_add, show dStart + (dCut - dStart) = dCut by omega]
  rw [← div_of_mod_mul (Nat.two_pow_pos (dB * dStart)), ← hpow, hsq, hpow,
      div_of_mod_mul (Nat.two_pow_pos (dB * dStart))]
theorem checkSYBud4Fast_sound {sp : SYSpec} {b4 : SYBud4} {w10 w11 w12 w50 w51 w52 : Nat}
    (hok : checkSYBud4Fast sp b4 w10 w11 w12 w50 w51 w52 = true) :
    checkSYBud4F sp b4 w10 w11 w12 w50 w51 w52 = true := by
  unfold checkSYBud4Fast chkB4PF at hok
  obtain ⟨hkqp, hok1⟩ := brec_f hok
  obtain ⟨hK, hqp⟩ := Bool.and_eq_true_iff.mp hkqp
  have hqp0 : 0 < sp.qp := sy_blt_true hqp
  dsimp only at hok1
  obtain ⟨hdcut_b, hok2⟩ := brec_f hok1
  obtain ⟨hdlt, hdle⟩ := Bool.and_eq_true_iff.mp hdcut_b
  obtain ⟨hhi, hok3⟩ := brec_f hok2
  let dB := Nat.mul sySlotW sp.K
  let dCut := dCB4 sp
  let bs := bB7F (mkPreO w10 w11 w12 w50 w51 w52) sp dB
    (Nat.shiftLeft 1 sp.shiftK) (Nat.sub (Nat.shiftLeft 1 sp.shiftK) 1)
    (Nat.sub (Nat.shiftLeft 1 (Nat.mul 10 sp.qp)) 1)
    (repK (Nat.sub 48 sp.shiftK) 1023 dB) (repK (Nat.sub 47 sp.shiftK) 1023 dB)
  have hlt_d : sp.dMin < dCut := sy_blt_true hdlt
  have hle_d : dCut ≤ sp.dMin + 2 ^ sp.tailDepth := by
    have h1 := sy_ble_true hdle; rw [sy_shl1_eq] at h1; exact h1
  obtain ⟨hres12, hjHi⟩ := Bool.and_eq_true_iff.mp hok3
  obtain ⟨hres_ok, hjLo⟩ := Bool.and_eq_true_iff.mp hres12
  let body (db pw mB mB2 sq : Nat) : Bool :=
    let frBits := Nat.mul db sp.dMin
    let tailBits := Nat.mul db (Nat.shiftLeft 1 sp.tailDepth)
    forceNat (Nat.mod (Nat.land sq (Nat.sub (Nat.shiftLeft 1 frBits) 1)) mB2) fun rem =>
    forceNat (Nat.mod rem mB) fun cnt0 =>
    forceNat (Nat.div rem mB) fun deg0 =>
    forceNat (Nat.land (Nat.shiftRight sq frBits) (Nat.sub (Nat.shiftLeft 1 tailBits) 1)) fun tail =>
    let den := Nat.mul sp.phi mDen
    let shLo := Nat.sub 49 sp.shiftK
    let shHi := Nat.sub (Nat.add 49 sp.hiSh) sp.shiftK
    let tO := Nat.mul 2 sp.offset
    let tO2 := Nat.add tO 2
    forceNat (syLoCutFast sp.shiftK tO2 firstKnot) fun lo0 =>
    forceNat (syHiCutFast sp.shiftK tO firstKnot) fun hi0 =>
    tailScanBud4F sp b4 pw db den shLo shHi tO tO2 sp.tailDepth sp.dMin tail cnt0 deg0 0 lo0 0 hi0
      fun _ _ jLo _ jHi _ ok =>
        ok && Nat.beq jLo 18163 && Nat.beq jHi 18163
  have hbody : ∀ sq, crossSq7 dB dCut bs % 2 ^ (dB * dCut) = sq % 2 ^ (dB * dCut) →
      body dB (syPw sp.shiftK sp.hiSh) (Nat.sub (Nat.shiftLeft 1 dB) 1)
        (Nat.mul (Nat.sub (Nat.shiftLeft 1 dB) 1) (Nat.sub (Nat.shiftLeft 1 dB) 1)) sq = true := by
    intro sq hsq
    dsimp only [body]; simp only [fNat_eq]
    have hfront_eq : Nat.land sq (Nat.sub (Nat.shiftLeft 1 (Nat.mul dB sp.dMin)) 1) =
        Nat.land (crossSq7 dB dCut bs) (Nat.sub (Nat.shiftLeft 1 (Nat.mul dB sp.dMin)) 1) := by
      rw [land_mod, land_mod]
      change sq % 2 ^ (dB * sp.dMin) = crossSq7 dB dCut bs % 2 ^ (dB * sp.dMin)
      rw [← mod_pow2_le (x := sq) (Nat.mul_le_mul_left dB (by omega : sp.dMin ≤ dCut)),
          ← hsq, mod_pow2_le (Nat.mul_le_mul_left dB (by omega : sp.dMin ≤ dCut))]
    rw [hfront_eq, ← syLoCutFastFast_eq, ← syHiCutFastFast_eq]
    have ⟨ht_lt, ht_mod⟩ := extract_tail_mod (dB := dB) hlt_d hle_d hsq
    have hts := scanB4_snd sp b4 (syPw sp.shiftK sp.hiSh) dB (Nat.mul sp.phi mDen)
      (Nat.sub 49 sp.shiftK) (Nat.sub (Nat.add 49 sp.hiSh) sp.shiftK)
      (Nat.mul 2 sp.offset) (Nat.add (Nat.mul 2 sp.offset) 2) dCut
      sp.tailDepth sp.dMin _ _ _ hlt_d ht_lt ht_mod hres_ok
      (fun _ _ jLo _ jHi _ ok => ok && Nat.beq jLo 18163 && Nat.beq jHi 18163)
    rw [hts]; dsimp only; rw [hjLo, hjHi]; rfl
  have heq := polySq_mod hqp0 w10 w11 w12 w50 w51 w52 dCut bs rfl hhi body
    (fun sq hsq => (hbody _ rfl).trans (hbody sq hsq).symm)
  unfold checkSYBud4F; change withSYPolySq sp w10 w11 w12 w50 w51 w52 body = true
  rw [← heq]; exact hbody _ rfl
private theorem pow_mod_sq {B : Nat} (hB : 2 ≤ B) :
    ∀ (D : Nat), (B ^ D) % ((B - 1) * (B - 1)) = (1 + D * (B - 1)) % ((B - 1) * (B - 1))
  | 0 => by simp
  | D + 1 => by
    let M := B - 1
    let M2 := M * M
    have hB1 : B = 1 + M := by omega
    have hlhs : B ^ (D + 1) = B ^ D * (1 + M) := by rw [Nat.pow_succ, hB1]
    change (B ^ (D + 1)) % M2 = (1 + (D + 1) * M) % M2
    rw [hlhs, Nat.mul_mod, pow_mod_sq hB D, ← Nat.mul_mod]
    have hexp : (1 + D * M) * (1 + M) = (1 + (D + 1) * M) + M2 * D := by
      have h1 : (1 + D * M) * (1 + M) = (1 + D * M) * 1 + (1 + D * M) * M := Nat.mul_add _ _ _
      have h2 : (1 + D * M) * 1 = 1 + D * M := Nat.mul_one _
      have h3 : (1 + D * M) * M = 1 * M + (D * M) * M := Nat.add_mul _ _ _
      have h4 : (D + 1) * M = D * M + 1 * M := Nat.add_mul _ _ _
      have h5 : (D * M) * M = M2 * D := by
        dsimp only [M2]; rw [Nat.mul_assoc D M M, Nat.mul_comm D (M * M)]
      omega
    rw [hexp, Nat.add_mul_mod_self_left]
private theorem incFrontRem_eq {dB modB modB2 sqTrunc sq dPrev remPrev dCur dCA : Nat}
    (hK : 0 < dB)
    (hmB : modB = 2 ^ dB - 1) (hmB2 : modB2 = modB * modB)
    (hle1 : dPrev ≤ dCur) (hle2 : dCur ≤ dCA)
    (hsq : sqTrunc % 2 ^ (dB * dCA) = sq % 2 ^ (dB * dCA))
    (hprev : remPrev = (sq % 2 ^ (dB * dPrev)) % modB2) :
    incRemF dB modB modB2 sqTrunc dPrev remPrev dCur = (sq % 2 ^ (dB * dCur)) % modB2 := by
  unfold incRemF
  have hsq_cur : sqTrunc % 2 ^ (dB * dCur) = sq % 2 ^ (dB * dCur) := by
    rw [← mod_pow2_le (x := sqTrunc) (Nat.mul_le_mul_left dB hle2), hsq,
        mod_pow2_le (Nat.mul_le_mul_left dB hle2)]
  cases hd0 : Nat.beq dPrev 0 with
  | true =>
    have hp0 := sy_beq_true hd0; subst hp0; dsimp only
    have hm0 : Nat.mul dB 0 = 0 := Nat.mul_zero dB
    have hs0 : Nat.sub dCur 0 = dCur := Nat.sub_zero dCur
    rw [hm0, hs0, land_mod, sy_shr_div, Nat.pow_zero, Nat.div_one]
    change (sqTrunc % 2 ^ (dB * dCur)) % modB2 = _
    rw [hsq_cur]
  | false =>
    dsimp only
    rw [land_mod, sy_shr_div]
    let b0 := dB * dPrev
    let delta := dB * (dCur - dPrev)
    let b1 := dB * dCur
    have hb_sum : b0 + delta = b1 := by
      dsimp only [b0, delta, b1]; rw [← Nat.mul_add, show dPrev + (dCur - dPrev) = dCur by omega]
    have hpow_sum : 2 ^ b1 = 2 ^ b0 * 2 ^ delta := by rw [← hb_sum, Nat.pow_add]
    have hmid_eq : (sqTrunc / 2 ^ b0) % 2 ^ delta = (sq % 2 ^ b1) / 2 ^ b0 := by
      rw [← hsq_cur, hpow_sum, div_of_mod_mul (Nat.two_pow_pos b0)]
    change (remPrev + ((1 + dPrev * modB) % modB2) * (((sqTrunc / 2 ^ b0) % 2 ^ delta) % modB2)) % modB2 =
      (sq % 2 ^ b1) % modB2
    rw [hmid_eq]
    let X := sq % 2 ^ b1
    have hX_split : X % 2 ^ b0 + 2 ^ b0 * (X / 2 ^ b0) = X := Nat.mod_add_div X (2 ^ b0)
    have hX_lo : X % 2 ^ b0 = sq % 2 ^ b0 := by
      dsimp only [X]; exact mod_pow2_le (Nat.mul_le_mul_left dB hle1)
    have hB2 : 2 ≤ 2 ^ dB := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ dB by omega)
    have hpow_B : (2 ^ b0) % modB2 = (1 + dPrev * modB) % modB2 := by
      dsimp only [b0]; rw [Nat.pow_mul, hmB2, hmB]
      exact pow_mod_sq hB2 dPrev
    calc (remPrev + ((1 + dPrev * modB) % modB2) * ((X / 2 ^ b0) % modB2)) % modB2
        = (remPrev + ((2 ^ b0) % modB2) * ((X / 2 ^ b0) % modB2)) % modB2 := by rw [← hpow_B]
      _ = (remPrev % modB2 + (2 ^ b0 * (X / 2 ^ b0)) % modB2) % modB2 := by
          rw [Nat.add_mod remPrev, ← Nat.mul_mod, ← Nat.add_mod]
      _ = ((X % 2 ^ b0) % modB2 + (2 ^ b0 * (X / 2 ^ b0)) % modB2) % modB2 := by
          rw [hprev, ← hX_lo, Nat.mod_mod]
      _ = X % modB2 := by rw [← Nat.add_mod, hX_split]
private theorem chkWinsIF_snd {sp : SYSpec}
    {dB pw modB modB2 dCA sqTrunc sq : Nat}
    (hK : 0 < dB)
    (hsp_pw : pw = syPw sp.shiftK sp.hiSh)
    (hmB : modB = Nat.sub (Nat.shiftLeft 1 dB) 1)
    (hmB2 : modB2 = Nat.mul modB modB)
    (hsq : sqTrunc % 2 ^ (dB * dCA) = sq % 2 ^ (dB * dCA)) :
    ∀ (wins : List SYWinSpec) (dPrev remPrev : Nat),
      dPrev ≤ dCA →
      remPrev = (sq % 2 ^ (dB * dPrev)) % modB2 →
      chkWinsIF sp dB pw modB modB2 dCA sqTrunc dPrev remPrev wins = true →
      wins.all (checkSYWinOnSqF sp dB pw modB modB2 sq) = true
  | [], _, _, _, _, _ => rfl
  | w :: ws, dPrev, remPrev, hdprev_le, hprev, hok => by
    unfold chkWinsIF at hok
    obtain ⟨hg, hok1⟩ := brec_f hok
    obtain ⟨hg123, hg4⟩ := Bool.and_eq_true_iff.mp hg
    obtain ⟨hg12, hg3⟩ := Bool.and_eq_true_iff.mp hg123
    obtain ⟨hg1, hg2⟩ := Bool.and_eq_true_iff.mp hg12
    have hle1 : dPrev ≤ w.dStart := sy_ble_true hg1
    have hltW : w.dStart < dCW sp w := sy_blt_true hg2
    have hleW : dCW sp w ≤ w.dStart + 2 ^ w.sliceDepth := by
      have h := sy_ble_true hg3; rw [sy_shl1_eq] at h; exact h
    have hleAll : dCW sp w ≤ dCA := sy_ble_true hg4
    dsimp only at hok1
    obtain ⟨hwin, hrest⟩ := brec_f hok1
    have hmB' : modB = 2 ^ dB - 1 := by rw [hmB, sy_mask_eq]
    have hrem_eq : incRemF dB modB modB2 sqTrunc dPrev remPrev w.dStart =
        (sq % 2 ^ (dB * w.dStart)) % modB2 :=
      incFrontRem_eq hK hmB' hmB2 hle1 (by omega) hsq hprev
    rw [List.all_cons, Bool.and_eq_true_iff]
    refine ⟨?_, chkWinsIF_snd hK hsp_pw hmB hmB2 hsq ws w.dStart _ (by omega) hrem_eq hrest⟩
    unfold chkWinPF at hwin
    unfold checkSYWinOnSqF; simp only [fNat_eq]
    have hfront_orig : Nat.mod (Nat.land sq (Nat.sub (Nat.shiftLeft 1 (Nat.mul dB w.dStart)) 1)) modB2 =
        incRemF dB modB modB2 sqTrunc dPrev remPrev w.dStart := by
      rw [land_mod, hrem_eq]; rfl
    rw [hfront_orig]
    have hsq_w : sqTrunc % 2 ^ (dB * dCW sp w) = sq % 2 ^ (dB * dCW sp w) := by
      rw [← mod_pow2_le (x := sqTrunc) (Nat.mul_le_mul_left dB hleAll), hsq,
          mod_pow2_le (Nat.mul_le_mul_left dB hleAll)]
    have ⟨ht_lt, ht_mod⟩ := extract_tail_mod (dB := dB) hltW hleW hsq_w
    obtain ⟨hres12, hjHi⟩ := Bool.and_eq_true_iff.mp hwin
    obtain ⟨hres_ok, hjLo⟩ := Bool.and_eq_true_iff.mp hres12
    rw [← syLoCutFastFast_eq, ← syHiCutFastFast_eq]
    have hts := scanW_snd sp w pw dB
      (Nat.mul (Nat.mul (Nat.mul sp.phi w.sD) w.sD) mDen)
      (Nat.sub 49 sp.shiftK) (Nat.sub (Nat.add 49 sp.hiSh) sp.shiftK)
      (Nat.div knotStep w.sD) (Nat.mul 2 sp.offset) (Nat.add (Nat.mul 2 sp.offset) 2) (dCW sp w)
      w.sliceDepth w.dStart _ _ _ hltW ht_lt ht_mod hres_ok
      (fun _ _ jLo _ jHi _ ok => ok && Nat.beq jLo (Nat.add w.jjEnd w.kSup) && Nat.beq jHi (Nat.add w.jjEnd w.kSup))
    rw [hts]; dsimp only; rw [hjLo, hjHi]; rfl
theorem checkSYMultiFast_sound {sp : SYSpec} {w10 w11 w12 w50 w51 w52 : Nat} {wins : List SYWinSpec}
    (hok : checkSYMultiFast sp w10 w11 w12 w50 w51 w52 wins = true) :
    checkSYMultiF sp w10 w11 w12 w50 w51 w52 wins = true := by
  unfold checkSYMultiFast chkMulPF at hok
  obtain ⟨hkqp, hok1⟩ := brec_f hok
  obtain ⟨hK, hqp⟩ := Bool.and_eq_true_iff.mp hkqp
  have hK0 : 0 < Nat.mul sySlotW sp.K := by
    have := sy_blt_true hK; unfold sySlotW; change 0 < 64 * sp.K; omega
  have hqp0 : 0 < sp.qp := sy_blt_true hqp
  obtain ⟨hhi, hok2⟩ := brec_f hok1
  let dB := Nat.mul sySlotW sp.K
  let dCA := maxDCutWins sp wins
  let bs := bB7F (mkPreO w10 w11 w12 w50 w51 w52) sp dB
    (Nat.shiftLeft 1 sp.shiftK) (Nat.sub (Nat.shiftLeft 1 sp.shiftK) 1)
    (Nat.sub (Nat.shiftLeft 1 (Nat.mul 10 sp.qp)) 1)
    (repK (Nat.sub 48 sp.shiftK) 1023 dB) (repK (Nat.sub 47 sp.shiftK) 1023 dB)
  have hbody : ∀ sq, crossSq7 dB dCA bs % 2 ^ (dB * dCA) = sq % 2 ^ (dB * dCA) →
      wins.all (checkSYWinOnSqF sp dB (syPw sp.shiftK sp.hiSh) (Nat.sub (Nat.shiftLeft 1 dB) 1)
        (Nat.mul (Nat.sub (Nat.shiftLeft 1 dB) 1) (Nat.sub (Nat.shiftLeft 1 dB) 1)) sq) = true := by
    intro sq hsq
    have hrem0 : 0 = (sq % 2 ^ (dB * 0)) % (Nat.mul (Nat.sub (Nat.shiftLeft 1 dB) 1) (Nat.sub (Nat.shiftLeft 1 dB) 1)) := by
      rw [Nat.mul_zero, Nat.pow_zero, Nat.mod_one, Nat.zero_mod]
    exact chkWinsIF_snd hK0 rfl rfl rfl hsq wins 0 0 (Nat.zero_le _) hrem0 hok2
  have heq := polySq_mod hqp0 w10 w11 w12 w50 w51 w52 dCA bs rfl hhi
    (fun db pw mB mB2 sq => wins.all (checkSYWinOnSqF sp db pw mB mB2 sq))
    (fun sq hsq => (hbody _ rfl).trans (hbody sq hsq).symm)
  unfold checkSYMultiF; rw [← heq]; exact hbody _ rfl
private theorem checkSYBinItems_mem {pre : SYPreOcts} :
    ∀ {items : List SYBinItem} {item : SYBinItem},
      checkSYBinItems pre items = true → item ∈ items → checkSYBinOne pre item = true
  | [], _, _, hmem => by cases hmem
  | x :: xs, item, hok, hmem => by
    unfold checkSYBinItems at hok
    obtain ⟨hx, hxs⟩ := brec_f hok
    cases hmem with
    | head => exact hx
    | tail _ hm => exact checkSYBinItems_mem hxs hm
theorem syBinBud4_at {w10 w11 w12 w50 w51 w52 : Nat} {items : List SYBinItem} {sp : SYSpec} {b4 : SYBud4}
    (hok : checkSYBinFast w10 w11 w12 w50 w51 w52 items = true)
    (hmem : SYBinItem.bud4 sp b4 ∈ items) :
    sySpecOk sp = true ∧ checkSYBud4F sp b4 w10 w11 w12 w50 w51 w52 = true := by
  have hone := checkSYBinItems_mem hok hmem
  unfold checkSYBinOne at hone
  obtain ⟨hsp, hchk⟩ := brec_f hone
  exact ⟨sySpecOkFast_sound hsp, checkSYBud4Fast_sound hchk⟩
theorem syBinMulti_at {w10 w11 w12 w50 w51 w52 : Nat} {items : List SYBinItem} {sp : SYSpec} {wins : List SYWinSpec}
    (hok : checkSYBinFast w10 w11 w12 w50 w51 w52 items = true)
    (hmem : SYBinItem.multi sp wins ∈ items) :
    sySpecOk sp = true ∧ checkSYMultiF sp w10 w11 w12 w50 w51 w52 wins = true := by
  have hone := checkSYBinItems_mem hok hmem
  unfold checkSYBinOne at hone
  obtain ⟨hsp, hchk⟩ := brec_f hone
  exact ⟨sySpecOkFast_sound hsp, checkSYMultiFast_sound hchk⟩
theorem sySingleMulti_sound {sp : SYSpec} {w10 w11 w12 w50 w51 w52 : Nat} {wins : List SYWinSpec}
    (hok : checkSYSingleMultiFast sp w10 w11 w12 w50 w51 w52 wins = true) :
    sySpecOk sp = true ∧ checkSYMultiF sp w10 w11 w12 w50 w51 w52 wins = true := by
  unfold checkSYSingleMultiFast at hok
  obtain ⟨hsp, hchk⟩ := brec_f hok
  exact ⟨sySpecOkFast_sound hsp, checkSYMultiFast_sound hchk⟩
end
end Conjectures.Goldbach.BmorPsiPerQSmall
