import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.M4dStage3bBatch
import Conjectures.Goldbach.BmorPsiPerQSmall.MidBktKernelV4

noncomputable section
namespace Conjectures.Goldbach.BmorPsiPerQSmall

open Finset Bmor10797aCore.Edges Bmor10797aCore.Density Bmor10797aCore.SparsePeriod
open Bmor10797aCore.SparseScan Bmor10797aCore.EndpointRank Bmor10797aCore.LogShort
open Bmor10797aCore.AtomTuples Bmor10797aCore.BinTransfer Bmor10797aCore.ShortMass
open Bmor10797aCore.Stage3Bridge Bmor10797aCore.WheelSheets Bmor10797aCore.Stage1Bridge
open Bmor10797aCore.RegState Bmor10797aCore.IntegerNode Bmor10797aCore.Grid
open Bmor10797aCore.Boxes Bmor10797aConv Bmor10797aCore.FastMu Bmor10797aCore.Center
open Bmor10797aCore.SharpLong Bmor10797aCore.WheelCert Bmor10797aCore Bmor10797aEngine

def leafRefHoist1042Fast (S M0v D phiQ dDen fWd c420phi c420fWd dDenPhiM resvPhi c1042phi : ℕ)
    (xPrev x xNext j rc invLo invHi t23PosLo t23NegLo t23PosHi t23NegHi biasLo biasHi : ℕ) :
    Bool × ℕ × ℕ :=
  let jM_lo := Nat.sub j M0v
  let jM_hi := Nat.add jM_lo 1
  let c1 := Nat.mul c420phi x
  let pLo := Nat.mul c1 (Nat.mul invLo jM_lo)
  let pHi := Nat.mul c1 (Nat.mul invHi jM_hi)
  let dx := Nat.mul dDen x
  let t4NegLo := Nat.div (Nat.sub (Nat.add dx phiQ) 1) phiQ
  let t4NegHi := Nat.div dx phiQ
  let cbLoPos := Nat.add pLo t23PosLo
  let cbLoNeg := Nat.add t23NegLo t4NegLo
  let cbHiPos := Nat.add pHi t23PosHi
  let cbHiNeg := Nat.add t23NegHi t4NegHi
  let jS1 := Nat.add (Nat.add j S) 1
  let aLo := Nat.mul c1042phi jS1
  let bLo := Nat.mul aLo fWd
  let errLo := Nat.mul c420fWd (Nat.mul (Nat.mul rc D) (Nat.add j 1))
  let numLoPos := Nat.add (Nat.mul dDen (Nat.mul (Nat.mul 1042 jS1) (Nat.add (Nat.sub xNext x) resvPhi)))
    (Nat.add (Nat.mul aLo (Nat.add cbLoNeg errLo)) (Nat.add (Nat.mul bLo biasLo) (Nat.sub bLo 1)))
  let numLoNeg := Nat.add (Nat.mul dDenPhiM x) (Nat.mul aLo cbLoPos)
  let rLo := Nat.div (Nat.sub numLoPos numLoNeg) bLo
  let aHi := Nat.mul c1042phi (Nat.add j 1)
  let bHi := Nat.mul aHi fWd
  let errHi := Nat.mul c420fWd (Nat.mul (Nat.add (Nat.mul rc D) 11) (Nat.add j 1))
  let numHiPos := Nat.add (Nat.mul dDenPhiM xPrev)
    (Nat.add (Nat.mul bHi biasHi) (Nat.mul aHi cbHiNeg))
  let numHiNeg := Nat.add (Nat.mul dDen (Nat.mul (Nat.mul 1042 (Nat.add j 1)) (Nat.add (Nat.sub x xPrev) resvPhi)))
    (Nat.mul aHi (Nat.add cbHiPos errHi))
  let okHi := Nat.ble numHiNeg numHiPos
  let rHi := Nat.div (Nat.sub numHiPos numHiNeg) bHi
  (okHi, rLo, rHi)

def leafOkFlagLo (loBound jMin jMax hiBound xPrev x xNext j rLo rHi pow72 : ℕ) : Bool :=
  Nat.ble 100000 x && Nat.ble x 1200000000000 && Nat.ble 100000 xNext &&
  Nat.ble xPrev x && Nat.ble x xNext &&
  Nat.blt 0 rLo && Nat.blt rLo pow72 && Nat.blt 0 rHi && Nat.blt rHi pow72 &&
  (if Nat.beq j jMin then Nat.ble x loBound else true) &&
  (if Nat.beq j jMax then Nat.ble hiBound x else true)

def leafStrideNode1042 (loBound u0 stride3 M0v bMLo D phiQ dDen fWd c420phi c420FphiB c420fWd dDenPhiM resvPhi c1042phi wbBA wbBABC W winBase jMin jMax hiBound dMaxBatch pow72 pow73 t : ℕ)
    (esTail : List ℕ) (dCur : ℕ) (dLogsTail : List ℕ) (rCur : RegNat) : RefTreeStateStride :=
  let S := Nat.mul 3 stride3
  let u := Nat.add u0 (Nat.mul t S)
  let j := Nat.add winBase u
  match esTail with
  | xPrev :: x :: xNext :: rest =>
    let dTarget := Nat.div x B0
    if Nat.blt dTarget dCur || Nat.blt dMaxBatch dTarget then
      ⟨false, 0, 0, x :: xNext :: rest, dCur, dLogsTail, rCur⟩
    else
      match advanceRegNat W c420FphiB bMLo (Nat.sub dTarget dCur) dCur dLogsTail rCur with
      | none => ⟨false, 0, 0, x :: xNext :: rest, dCur, dLogsTail, rCur⟩
      | some (d', dLogs', r') =>
        let tri := Nat.shiftLeft (Nat.shiftRight (Nat.mul u (Nat.add u 1)) 1) 29
        let u1 := Nat.add u 1
        let biasLo := Nat.add (Nat.add B_ref (Nat.mul u1 wbBABC)) tri
        let biasHi := Nat.add (Nat.add B_ref (Nat.mul u1 wbBA)) tri
        match leafRefHoist1042Fast S M0v D phiQ dDen fWd c420phi c420fWd dDenPhiM resvPhi c1042phi xPrev x xNext j
          r'.c r'.invLo r'.invHi r'.t23PosLo r'.t23NegLo r'.t23PosHi r'.t23NegHi biasLo biasHi with
        | (okLeaf, rLo, rHi) =>
          Bmor10797aEngine.forceN rLo fun rLoF =>
          Bmor10797aEngine.forceN rHi fun rHiF =>
          if okLeaf && leafOkFlagLo loBound jMin jMax hiBound xPrev x xNext j rLoF rHiF pow72 then
            ⟨true, rLoF, Nat.sub pow73 rHiF, x :: xNext :: rest, d', dLogs', r'⟩
          else ⟨false, 0, 0, x :: xNext :: rest, d', dLogs', r'⟩
  | _ => ⟨false, 0, 0, esTail, dCur, dLogsTail, rCur⟩

def buildRefTree1042 (loBound u0 stride3 M0v bMLo D phiQ dDen fWd c420phi c420FphiB c420fWd dDenPhiM resvPhi c1042phi wbBA wbBABC W winBase jMin jMax hiBound dMaxBatch pow72 pow73 : ℕ)
    (fuel t0 cnt : ℕ) (es : List ℕ) (dCur : ℕ) (dLogs : List ℕ) (rCur : RegNat) : RefTreeStateStride :=
  @Nat.rec (fun _ => ℕ → ℕ → List ℕ → ℕ → List ℕ → RegNat → RefTreeStateStride)
    (fun t0 cnt es dCur dLogs rCur =>
      if Nat.beq cnt 0 then ⟨true, 0, 0, es, dCur, dLogs, rCur⟩
      else leafStrideNode1042 loBound u0 stride3 M0v bMLo D phiQ dDen fWd c420phi c420FphiB c420fWd dDenPhiM resvPhi c1042phi wbBA wbBABC W winBase jMin jMax hiBound dMaxBatch pow72 pow73
        t0 es dCur dLogs rCur)
    (fun _ ih t0 cnt es dCur dLogs rCur =>
      if Nat.ble cnt 1 then
        if Nat.beq cnt 0 then ⟨true, 0, 0, es, dCur, dLogs, rCur⟩
        else leafStrideNode1042 loBound u0 stride3 M0v bMLo D phiQ dDen fWd c420phi c420FphiB c420fWd dDenPhiM resvPhi c1042phi wbBA wbBABC W winBase jMin jMax hiBound dMaxBatch pow72 pow73
          t0 es dCur dLogs rCur
      else
        let nL := Nat.div cnt 2
        let nR := Nat.sub cnt nL
        match ih t0 nL es dCur dLogs rCur with
        | ⟨okL, loL, hiL, esL, dL, dlL, rL⟩ =>
          if !okL then ⟨false, loL, hiL, esL, dL, dlL, rL⟩
          else
            match ih (Nat.add t0 nL) nR esL dL dlL rL with
            | ⟨okR, loR, hiR, esR, dR, dlR, rR⟩ =>
              if !okR then ⟨false, loR, hiR, esR, dR, dlR, rR⟩
              else
                let sh := Nat.mul (Nat.mul 81 stride3) nL
                let loM := if Nat.beq loR 0 then loL else Nat.add loL (Nat.shiftLeft loR sh)
                let hiM := if Nat.beq hiR 0 then hiL else Nat.add hiL (Nat.shiftLeft hiR sh)
                fBeq loM fun loM' =>
                fBeq hiM fun hiM' =>
                ⟨true, loM', hiM', esR, dR, dlR, rR⟩)
    fuel t0 cnt es dCur dLogs rCur

def buildRefZonesAux1042 (loBound fuel M0v bMLo D phiQ dDen fWd c420phi c420FphiB c420fWd dDenPhiM resvPhi c1042phi wbBA wbBABC
    W winBase jMin jMax hiBound dMaxBatch pow72 pow73 winTileLo m288 : ℕ)
    (ewinTiles dLogList : List ℕ) : List (ℕ × ℕ) → RefZonesAcc → RefZonesAcc
  | [], acc => acc
  | (s, n) :: rest, acc =>
    if !acc.ok then acc
    else
      let stepS := Nat.mul 3 s
      let u0 := Nat.add acc.uEnd stepS
      let mStart := Nat.add acc.mEnd s
      let es := extractZoneEdges m288 winTileLo ewinTiles (Nat.add winBase acc.uEnd) stepS (Nat.add n 2)
      let st := buildRefTree1042 loBound u0 s M0v bMLo D phiQ dDen fWd c420phi c420FphiB c420fWd
        dDenPhiM resvPhi c1042phi wbBA wbBABC W winBase jMin jMax hiBound dMaxBatch pow72 pow73
        fuel 0 n es acc.dCur acc.dLogs acc.rCur
      if !st.ok then ⟨false, 0, 0, 0, 0, s, st.dCur, st.dLogs, st.rCur⟩
      else
        let sh := Nat.mul 81 mStart
        @fBeq RefZonesAcc (Nat.add acc.loW (Nat.shiftLeft st.loW sh)) fun loW' =>
        @fBeq RefZonesAcc (Nat.add acc.hiDiffW (Nat.shiftLeft st.hiDiffW sh)) fun hiDiffW' =>
        buildRefZonesAux1042 loBound fuel M0v bMLo D phiQ dDen fWd c420phi c420FphiB c420fWd
          dDenPhiM resvPhi c1042phi wbBA wbBABC W winBase jMin jMax hiBound dMaxBatch pow72 pow73 winTileLo m288
          ewinTiles dLogList rest
          ⟨true, loW', hiDiffW', Nat.add acc.uEnd (Nat.mul n stepS), Nat.add acc.mEnd (Nat.mul n s),
            s, st.dCur, st.dLogs, st.rCur⟩

def buildRefZones1042 (loBound fuel M0v bMLo D phiQ dDen fWd c420phi c420FphiB c420fWd dDenPhiM resvPhi c1042phi wbBA wbBABC
    W winBase jMin jMax hiBound dMaxBatch pow72 pow73 winTileLo m288 : ℕ)
    (ewinTiles dLogList : List ℕ) (zones : List (ℕ × ℕ)) (dCur : ℕ) (dLogs : List ℕ) (rCur : RegNat) : RefZonesAcc :=
  match zones with
  | [] => ⟨false, 0, 0, 0, 0, 0, dCur, dLogs, rCur⟩
  | (s0, n0) :: rest =>
    let stepS0 := Nat.mul 3 s0
    let es0 := extractZoneEdges m288 winTileLo ewinTiles (Nat.sub jMin stepS0) stepS0 (Nat.add n0 3)
    let st0 := buildRefTree1042 loBound 8 s0 M0v bMLo D phiQ dDen fWd c420phi c420FphiB c420fWd
      dDenPhiM resvPhi c1042phi wbBA wbBABC W winBase jMin jMax hiBound dMaxBatch pow72 pow73
      fuel 0 (Nat.add n0 1) es0 dCur dLogs rCur
    if !st0.ok then ⟨false, 0, 0, 0, 0, s0, st0.dCur, st0.dLogs, st0.rCur⟩
    else
      @fBeq RefZonesAcc (Nat.shiftLeft st0.loW 162) fun loW0 =>
      @fBeq RefZonesAcc (Nat.shiftLeft st0.hiDiffW 162) fun hiDiffW0 =>
      buildRefZonesAux1042 loBound fuel M0v bMLo D phiQ dDen fWd c420phi c420FphiB c420fWd
        dDenPhiM resvPhi c1042phi wbBA wbBABC W winBase jMin jMax hiBound dMaxBatch pow72 pow73 winTileLo m288
        ewinTiles dLogList rest
        ⟨true, loW0, hiDiffW0, Nat.add 8 (Nat.mul n0 stepS0), Nat.add 2 (Nat.mul n0 s0),
          s0, st0.dCur, st0.dLogs, st0.rCur⟩

def buildModRefZones1042 (loBound : ℕ) (b : BucketCfg) (dLogWord : ℕ) (ewinTiles : List ℕ) (m : ModCfg21) : RefZonesAcc :=
  let phiQ := 2 * m.dims.prod * m.h
  let dDen := 420 * b.M * F * m.wd
  let fWd := F * m.wd
  let c420phi := 420 * phiWheel
  let c420FphiB := 420 * F * phiWheel * B0
  let c420fWd := Nat.mul 420 fWd
  let dDenPhiM := dDen.mul (phiQ.mul b.M)
  let resvPhi := m.resv.mul phiQ
  let c1042phi := Nat.mul 1042 phiQ
  let wbBA := m.winBase.mul B_A
  let wbBABC := wbBA.add B_C
  let dLogList := unpack24Tree 14 dLogWord (b.dMaxBatch + 1) []
  match advanceRegNat m.W c420FphiB (b.bb - b.M) 36 0 (dropN 1 dLogList) RegNat.empty with
  | none => ⟨false, 0, 0, 0, 0, 0, 0, [], RegNat.empty⟩
  | some (dCur, dLogs, rCur) =>
    buildRefZones1042 loBound 20 b.M (b.bb - b.M) m.D phiQ dDen fWd c420phi c420FphiB c420fWd
      dDenPhiM resvPhi c1042phi wbBA wbBABC m.W m.winBase m.jMin m.jMax m.hiBound b.dMaxBatch
      (Nat.shiftLeft 1 72) (Nat.shiftLeft 1 73) b.winTileLo (Nat.sub (Nat.shiftLeft 1 288) 1) ewinTiles dLogList
      m.zones dCur dLogs rCur

def verifyModCore21_1042 (b : BucketCfg) (m : ModCfg21) (st : RefZonesAcc) (T1 : List ℕ) : Bool :=
  let pref2 := Nat.sub m.winBase (Nat.mul 2 b.off)
  let pref3 := Nat.sub m.winBase (Nat.mul 3 b.off)
  let pref4 := Nat.sub m.winBase (Nat.mul 4 b.off)
  let pref5 := Nat.sub m.winBase (Nat.mul 5 b.off)
  let pref6 := Nat.sub m.winBase (Nat.mul 6 b.off)
  let sh7 := Nat.sub (Nat.mul 7 b.off) m.winBase
  let winLen := Nat.mul 3 m.mBlk
  let len2 := Nat.add pref2 winLen
  let len3 := Nat.add pref3 winLen
  let len4 := Nat.add pref4 winLen
  let len5 := Nat.add pref5 winLen
  let len6 := Nat.add pref6 winLen
  let len7 := Nat.sub winLen sh7
  let len7s := Nat.sub len7 7
  let nCol63 := Nat.div (Nat.add (Nat.max b.lenB len2) 2) 3
  @fBeq Bool (sumT1Vec T1) fun s1 =>
  @fBeq Bool (widenWord 21 80 (Nat.add (Nat.log2 b.lenB) 1) s1) fun s1w =>
  @fBeq Bool (sMulStep80 s1w s1w (Nat.min b.lenB len2) (Nat.min b.lenB len2) len2) fun s2w =>
  @fBeq Bool (sMulStep80 s2w s1w (Nat.min len2 len3) (Nat.min b.lenB len3) len3) fun s3w =>
  @fBeq Bool (sMulStep80 s2w s2w (Nat.min len2 len4) (Nat.min len2 len4) len4) fun s4w =>
  @fBeq Bool (sMulStep80 s4w s1w (Nat.min len4 len5) (Nat.min b.lenB len5) len5) fun s5w =>
  @fBeq Bool (sMulStep80 s5w s1w (Nat.min len5 len6) (Nat.min b.lenB len6) len6) fun s6w =>
  @fBeq Bool (sMulStep80 s6w s1w (Nat.min len6 len7) (Nat.min b.lenB len7) len7) fun s7w =>
  let m27 := Nat.sub (2 ^ 27) 1
  Nat.beq (Nat.land s2w (Nat.mul (fastOnes 80 len2) m27)) s2w &&
  Nat.beq (Nat.land s3w (Nat.mul (fastOnes 80 len3) m27)) s3w &&
  Nat.beq (Nat.land s4w (Nat.mul (fastOnes 80 len4) m27)) s4w &&
  Nat.beq (Nat.land s5w (Nat.mul (fastOnes 80 len5) m27)) s5w &&
  Nat.beq (Nat.land s6w (Nat.mul (fastOnes 80 len6) m27)) s6w &&
  Nat.beq (Nat.land s7w (Nat.mul (fastOnes 80 len7) m27)) s7w &&
  let l1_2 := Nat.min b.lenB len2
  let l1_3 := Nat.min b.lenB len3
  let l1_5 := Nat.min b.lenB len5
  let l1_7 := Nat.min b.lenB len7
  Bmor10797aEngine.forceListN (runSq21 m.dims m.h (Nat.add (Nat.mul 21 (Nat.add l1_2 l1_2)) 16) len2 (truncVec21 l1_2 T1)) fun T2 =>
  Bmor10797aEngine.forceListN (runCyc21 m.dims m.h (Nat.add (Nat.mul 21 (Nat.add len3 l1_3)) 16) len3 (truncVec21 len3 T2) (truncVec21 l1_3 T1)) fun T3 =>
  Bmor10797aEngine.forceListN (runSq21 m.dims m.h (Nat.add (Nat.mul 21 (Nat.add len4 len4)) 16) len4 (truncVec21 len4 T2)) fun T4 =>
  Bmor10797aEngine.forceListN (runCyc21 m.dims m.h (Nat.add (Nat.mul 21 (Nat.add len5 l1_5)) 16) len5 (truncVec21 len5 T4) (truncVec21 l1_5 T1)) fun T5 =>
  Bmor10797aEngine.forceListN (runSq21 m.dims m.h (Nat.add (Nat.mul 21 (Nat.add len6 len6)) 16) len6 (truncVec21 len6 T3)) fun T6 =>
  Bmor10797aEngine.forceListN (runCyc21 m.dims m.h (Nat.add (Nat.mul 21 (Nat.add len7 l1_7)) 16) len7 (truncVec21 len7 T6) (truncVec21 l1_7 T1)) fun T7 =>
  @fBeq Bool (Nat.mul (fastOnes 63 nCol63) (Nat.sub (2 ^ 21) 1)) fun mCol63 =>
  let B63m1 := Nat.sub (2 ^ 63) 1
  let B80m1 := Nat.sub (2 ^ 80) 1
  Nat.beq (sumDigits21_63 mCol63 B63m1 T2) (Nat.mod s2w B80m1) &&
  Nat.beq (sumDigits21_63 mCol63 B63m1 T3) (Nat.mod s3w B80m1) &&
  Nat.beq (sumDigits21_63 mCol63 B63m1 T4) (Nat.mod s4w B80m1) &&
  Nat.beq (sumDigits21_63 mCol63 B63m1 T5) (Nat.mod s5w B80m1) &&
  Nat.beq (sumDigits21_63 mCol63 B63m1 T6) (Nat.mod s6w B80m1) &&
  Nat.beq (sumDigits21_63 mCol63 B63m1 T7) (Nat.mod s7w B80m1) &&
  let m20 := Nat.sub (2 ^ 20) 1
  checkWordMask (Nat.mul (fastOnes 21 len2) m20) T2 &&
  checkWordMask (Nat.mul (fastOnes 21 len5) m20) T5 &&
  checkWordMask (Nat.mul (fastOnes 21 len6) m20) T6 &&
  checkWordMask (Nat.mul (fastOnes 21 len7) m20) T7 &&
  forceS3BCtx21 (mkModS3BCtx21 b.off nCol63 m len7s st) fun ctx =>
  loopS3B21 ctx 1 T1 T2 T3 T4 T5 T6 T7

def verifyModFromBank1042 (loBound : ℕ) (b : BucketCfg) (dLogWord : ℕ) (ewinTiles : List ℕ)
    (chunkBanksQ : List (List (ℕ × ℕ × ℕ × ℕ))) (m : ModCfg21)
    (modGroups : List ℕ) (modSlots : List (ℕ × ℕ)) : Bool :=
  forceRefZonesAcc (buildModRefZones1042 loBound b dLogWord ewinTiles m) fun st =>
    if !(verifyMod21Meta b m modGroups modSlots && st.ok) then false else
    Bmor10797aEngine.forceListN (unpackModT1From21Q b.dTile b.skip0 b.lenB (b.chunkMeta.map Prod.snd) chunkBanksQ modGroups modSlots) fun T1 =>
    verifyModCore21_1042 b m st T1

def verifyModCore21_1042_hdr (b : BucketCfg) (m : ModCfg21)
    (T1 T2 T3 T4 T5 T6 T7 : List ℕ) : Bool :=
  let pref2 := Nat.sub m.winBase (Nat.mul 2 b.off)
  let pref3 := Nat.sub m.winBase (Nat.mul 3 b.off)
  let pref4 := Nat.sub m.winBase (Nat.mul 4 b.off)
  let pref5 := Nat.sub m.winBase (Nat.mul 5 b.off)
  let pref6 := Nat.sub m.winBase (Nat.mul 6 b.off)
  let sh7 := Nat.sub (Nat.mul 7 b.off) m.winBase
  let winLen := Nat.mul 3 m.mBlk
  let len2 := Nat.add pref2 winLen
  let len3 := Nat.add pref3 winLen
  let len4 := Nat.add pref4 winLen
  let len5 := Nat.add pref5 winLen
  let len6 := Nat.add pref6 winLen
  let len7 := Nat.sub winLen sh7
  let nCol63 := Nat.div (Nat.add (Nat.max b.lenB len2) 2) 3
  @fBeq Bool (sumT1Vec T1) fun s1 =>
  @fBeq Bool (widenWord 21 80 (Nat.add (Nat.log2 b.lenB) 1) s1) fun s1w =>
  @fBeq Bool (sMulStep80 s1w s1w (Nat.min b.lenB len2) (Nat.min b.lenB len2) len2) fun s2w =>
  @fBeq Bool (sMulStep80 s2w s1w (Nat.min len2 len3) (Nat.min b.lenB len3) len3) fun s3w =>
  @fBeq Bool (sMulStep80 s2w s2w (Nat.min len2 len4) (Nat.min len2 len4) len4) fun s4w =>
  @fBeq Bool (sMulStep80 s4w s1w (Nat.min len4 len5) (Nat.min b.lenB len5) len5) fun s5w =>
  @fBeq Bool (sMulStep80 s5w s1w (Nat.min len5 len6) (Nat.min b.lenB len6) len6) fun s6w =>
  @fBeq Bool (sMulStep80 s6w s1w (Nat.min len6 len7) (Nat.min b.lenB len7) len7) fun s7w =>
  let m27 := Nat.sub (2 ^ 27) 1
  Nat.beq (Nat.land s2w (Nat.mul (fastOnes 80 len2) m27)) s2w &&
  Nat.beq (Nat.land s3w (Nat.mul (fastOnes 80 len3) m27)) s3w &&
  Nat.beq (Nat.land s4w (Nat.mul (fastOnes 80 len4) m27)) s4w &&
  Nat.beq (Nat.land s5w (Nat.mul (fastOnes 80 len5) m27)) s5w &&
  Nat.beq (Nat.land s6w (Nat.mul (fastOnes 80 len6) m27)) s6w &&
  Nat.beq (Nat.land s7w (Nat.mul (fastOnes 80 len7) m27)) s7w &&
  @fBeq Bool (Nat.mul (fastOnes 63 nCol63) (Nat.sub (2 ^ 21) 1)) fun mCol63 =>
  let B63m1 := Nat.sub (2 ^ 63) 1
  let B80m1 := Nat.sub (2 ^ 80) 1
  Nat.beq (sumDigits21_63 mCol63 B63m1 T2) (Nat.mod s2w B80m1) &&
  Nat.beq (sumDigits21_63 mCol63 B63m1 T3) (Nat.mod s3w B80m1) &&
  Nat.beq (sumDigits21_63 mCol63 B63m1 T4) (Nat.mod s4w B80m1) &&
  Nat.beq (sumDigits21_63 mCol63 B63m1 T5) (Nat.mod s5w B80m1) &&
  Nat.beq (sumDigits21_63 mCol63 B63m1 T6) (Nat.mod s6w B80m1) &&
  Nat.beq (sumDigits21_63 mCol63 B63m1 T7) (Nat.mod s7w B80m1) &&
  let m20 := Nat.sub (2 ^ 20) 1
  checkWordMask (Nat.mul (fastOnes 21 len2) m20) T2 &&
  checkWordMask (Nat.mul (fastOnes 21 len5) m20) T5 &&
  checkWordMask (Nat.mul (fastOnes 21 len6) m20) T6 &&
  checkWordMask (Nat.mul (fastOnes 21 len7) m20) T7

def verifyModCore21_1042_staged (b : BucketCfg) (m : ModCfg21) (st : RefZonesAcc)
    (T1 T2 T3 T4 T5 T6 T7 : List ℕ) : Bool :=
  let pref2 := Nat.sub m.winBase (Nat.mul 2 b.off)
  let sh7 := Nat.sub (Nat.mul 7 b.off) m.winBase
  let winLen := Nat.mul 3 m.mBlk
  let len2 := Nat.add pref2 winLen
  let len7 := Nat.sub winLen sh7
  let len7s := Nat.sub len7 7
  let nCol63 := Nat.div (Nat.add (Nat.max b.lenB len2) 2) 3
  verifyModCore21_1042_hdr b m T1 T2 T3 T4 T5 T6 T7 &&
  forceS3BCtx21 (mkModS3BCtx21 b.off nCol63 m len7s st) fun ctx =>
  loopS3B21 ctx 1 T1 T2 T3 T4 T5 T6 T7

def loopS3B21Chunk (ctx : S3BCtx21) (salt : ℕ) :
    ℕ → List ℕ → List ℕ → List ℕ → List ℕ → List ℕ → List ℕ → List ℕ → Bool
  | 0, _, _, _, _, _, _, _ => true
  | k + 1, t1 :: r1, t2 :: r2, t3 :: r3, t4 :: r4, t5 :: r5, t6 :: r6, t7 :: r7 =>
    checkOneRes21 ctx salt t1 t2 t3 t4 t5 t6 t7 &&
      Bmor10797aEngine.forceN (Nat.add salt 1) fun salt' =>
      loopS3B21Chunk ctx salt' k r1 r2 r3 r4 r5 r6 r7
  | _ + 1, _, _, _, _, _, _, _ => false

def verifyModStaged1042 (loBound : ℕ) (b : BucketCfg) (dLogWord : ℕ) (ewinTiles : List ℕ)
    (m : ModCfg21) (modGroups : List ℕ) (modSlots : List (ℕ × ℕ))
    (T1 T2 T3 T4 T5 T6 T7 : List ℕ) : Bool :=
  forceRefZonesAcc (buildModRefZones1042 loBound b dLogWord ewinTiles m) fun st =>
    if !(verifyMod21Meta b m modGroups modSlots && st.ok) then false else
    verifyModCore21_1042_staged b m st T1 T2 T3 T4 T5 T6 T7

def extractChunkGroupRows (rowBase : ℕ) (modGroups : List ℕ) :
    List ℕ → List (List (ℕ × ℕ × ℕ × ℕ)) → List (ℕ × List (ℕ × ℕ × ℕ × ℕ))
  | nP :: ps, bkQ :: bks =>
    @fBeq (List (ℕ × List (ℕ × ℕ × ℕ × ℕ))) (Nat.mul nP rowBase) fun wLen =>
    forceQuadListF (modGroups.map fun gIdx => bkQ.getD gIdx (0, 0, 0, 0)) fun qs =>
    (wLen, qs) :: extractChunkGroupRows rowBase modGroups ps bks
  | _, _ => []

def mergeOneQuadFromRows (skip0 maskLen21 : ℕ) (rows : List (ℕ × List (ℕ × ℕ × ℕ × ℕ)))
    (locG q3 : ℕ) : ℕ :=
  let pairs := rows.map fun (wLen, qs) => (wLen, quadElem (qs.getD locG (0, 0, 0, 0)) q3)
  let wFull := merge21Tree 8 pairs
  @fBeq ℕ wFull fun wFull' =>
  Nat.land (Nat.shiftRight wFull' (Nat.mul 21 skip0)) maskLen21

def unpackSlotsForced (mask6_21 : ℕ) (quads : List (ℕ × ℕ × ℕ × ℕ)) : List (ℕ × ℕ) → List ℕ
  | [] => []
  | (locG, sIdx) :: rest =>
    @fBeq (List ℕ) (unpackSlotFromQuad21 mask6_21 quads locG sIdx) fun v =>
    v :: unpackSlotsForced mask6_21 quads rest

def unpackModT1Turbo (dTile skip0 lenB : ℕ) (chunkPages : List ℕ)
    (chunkBanksQ : List (List (ℕ × ℕ × ℕ × ℕ))) (modGroups : List ℕ) (modSlots : List (ℕ × ℕ)) : List ℕ :=
  let rowBase := Nat.shiftLeft 1 (Nat.add 8 dTile)
  let pSub := Bool.rec (Nat.add (Nat.log2 (Nat.sub lenB 1)) 1) 1 (Nat.ble lenB 1)
  @fBeq (List ℕ) (Nat.sub (Nat.shiftLeft 1 (Nat.mul 21 lenB)) 1) fun maskLen21 =>
  @fBeq (List ℕ) (Bmor10797aCore.Stage1Bridge.blockMask pSub 21 6) fun mask6_21 =>
  let rows := extractChunkGroupRows rowBase modGroups chunkPages chunkBanksQ
  let quads := (List.range modGroups.length).map fun locG =>
    (mergeOneQuadFromRows skip0 maskLen21 rows locG 0,
     mergeOneQuadFromRows skip0 maskLen21 rows locG 1,
     mergeOneQuadFromRows skip0 maskLen21 rows locG 2,
     mergeOneQuadFromRows skip0 maskLen21 rows locG 3)
  forceQuadListF quads fun quads' =>
  unpackSlotsForced mask6_21 quads' modSlots

def extractChunkGroupRows72 (rowBase mask18 : ℕ) (tbl21 : List (ℕ × ℕ × ℕ)) (modGroups : List ℕ) :
    List ℕ → List (List ℕ) → List (ℕ × List (ℕ × ℕ × ℕ × ℕ))
  | nP :: ps, bk72 :: bks =>
    @fBeq (List (ℕ × List (ℕ × ℕ × ℕ × ℕ))) (Nat.mul nP rowBase) fun wLen =>
    forceQuadListF (modGroups.map fun gIdx => unpackGroupQuads21Fast mask18 tbl21 (bk72.getD gIdx 0)) fun qs =>
    (wLen, qs) :: extractChunkGroupRows72 rowBase mask18 tbl21 modGroups ps bks
  | _, _ => []

def unpackModT1Turbo72 (dTile skip0 lenB : ℕ) (chunkPages : List ℕ)
    (chunkBanks72 : List (List ℕ)) (modGroups : List ℕ) (modSlots : List (ℕ × ℕ)) : List ℕ :=
  let p := Nat.add 8 dTile
  let rowBase := Nat.shiftLeft 1 p
  let pSub := Bool.rec (Nat.add (Nat.log2 (Nat.sub lenB 1)) 1) 1 (Nat.ble lenB 1)
  @fBeq (List ℕ) (Bmor10797aCore.Stage1Bridge.blockMask p 72 18) fun mask18 =>
  Bmor10797aEngine.forceTables (Bmor10797aCore.Stage1Bridge.tables p 21 72) fun tbl21 =>
  @fBeq (List ℕ) (Nat.sub (Nat.shiftLeft 1 (Nat.mul 21 lenB)) 1) fun maskLen21 =>
  @fBeq (List ℕ) (Bmor10797aCore.Stage1Bridge.blockMask pSub 21 6) fun mask6_21 =>
  let rows := extractChunkGroupRows72 rowBase mask18 tbl21 modGroups chunkPages chunkBanks72
  let quads := (List.range modGroups.length).map fun locG =>
    (mergeOneQuadFromRows skip0 maskLen21 rows locG 0,
     mergeOneQuadFromRows skip0 maskLen21 rows locG 1,
     mergeOneQuadFromRows skip0 maskLen21 rows locG 2,
     mergeOneQuadFromRows skip0 maskLen21 rows locG 3)
  forceQuadListF quads fun quads' =>
  unpackSlotsForced mask6_21 quads' modSlots

def sSigned {A : Type} (x : SignedNat) (f : SignedNat → A) : A :=
  match x with
  | ⟨neg, mag⟩ => Bmor10797aConv.strictN mag fun m => Bool.rec (f ⟨false, m⟩) (f ⟨true, m⟩) neg

def sTree {A : Type} : STree → (STree → A) → A
  | .leaf x, k => sSigned x fun x' => k (.leaf x')
  | .n2 a0 a1, k => sTree a0 fun a0' => sTree a1 fun a1' => k (.n2 a0' a1')
  | .n3 a0 a1 a2, k => sTree a0 fun a0' => sTree a1 fun a1' => sTree a2 fun a2' => k (.n3 a0' a1' a2')
  | .n4 a0 a1 a2 a3, k => sTree a0 fun a0' => sTree a1 fun a1' => sTree a2 fun a2' => sTree a3 fun a3' => k (.n4 a0' a1' a2' a3')

def normSH (neg : Bool) (mag : ℕ) : SignedNat := Bool.rec ⟨neg, mag⟩ ⟨false, 0⟩ (Nat.beq mag 0)
def negSH (x : SignedNat) : SignedNat := Bool.rec ⟨!x.neg, x.mag⟩ ⟨false, 0⟩ (Nat.beq x.mag 0)

def addSH (a b : SignedNat) : SignedNat :=
  Bool.rec
    (Bool.rec ⟨b.neg, Nat.sub b.mag a.mag⟩ (normSH a.neg (Nat.sub a.mag b.mag)) (Nat.ble b.mag a.mag))
    ⟨a.neg, Nat.add a.mag b.mag⟩
    (a.neg == b.neg)

def subSH (a b : SignedNat) : SignedNat := addSH a (negSH b)

def mulSH (a b : SignedNat) : SignedNat :=
  let m := Nat.mul a.mag b.mag
  Bool.rec ⟨xor a.neg b.neg, m⟩ ⟨false, 0⟩ (Nat.beq m 0)

def div2SH (a : SignedNat) : SignedNat := normSH a.neg (Nat.shiftRight a.mag 1)
def div3SH (a : SignedNat) : SignedNat := normSH a.neg (Nat.div a.mag 3)

def addTH : STree → STree → STree
  | .leaf a, .leaf b => .leaf (addSH a b)
  | .n2 a0 a1, .n2 b0 b1 => .n2 (addTH a0 b0) (addTH a1 b1)
  | .n3 a0 a1 a2, .n3 b0 b1 b2 => .n3 (addTH a0 b0) (addTH a1 b1) (addTH a2 b2)
  | .n4 a0 a1 a2 a3, .n4 b0 b1 b2 b3 => .n4 (addTH a0 b0) (addTH a1 b1) (addTH a2 b2) (addTH a3 b3)
  | a, _ => a

def subTH : STree → STree → STree
  | .leaf a, .leaf b => .leaf (subSH a b)
  | .n2 a0 a1, .n2 b0 b1 => .n2 (subTH a0 b0) (subTH a1 b1)
  | .n3 a0 a1 a2, .n3 b0 b1 b2 => .n3 (subTH a0 b0) (subTH a1 b1) (subTH a2 b2)
  | .n4 a0 a1 a2 a3, .n4 b0 b1 b2 b3 => .n4 (subTH a0 b0) (subTH a1 b1) (subTH a2 b2) (subTH a3 b3)
  | a, _ => a

def div2TH : STree → STree
  | .leaf a => .leaf (div2SH a)
  | .n2 a0 a1 => .n2 (div2TH a0) (div2TH a1)
  | .n3 a0 a1 a2 => .n3 (div2TH a0) (div2TH a1) (div2TH a2)
  | .n4 a0 a1 a2 a3 => .n4 (div2TH a0) (div2TH a1) (div2TH a2) (div2TH a3)

def div3TH : STree → STree
  | .leaf a => .leaf (div3SH a)
  | .n2 a0 a1 => .n2 (div3TH a0) (div3TH a1)
  | .n3 a0 a1 a2 => .n3 (div3TH a0) (div3TH a1) (div3TH a2)
  | .n4 a0 a1 a2 a3 => .n4 (div3TH a0) (div3TH a1) (div3TH a2) (div3TH a3)

def mulTH : List ℕ → STree → STree → STree
  | [], .leaf a, .leaf b => sSigned (mulSH a b) fun r => .leaf r
  | 2 :: ds, .n2 a0 a1, .n2 b0 b1 =>
    sTree (mulTH ds (addTH a0 a1) (addTH b0 b1)) fun pp =>
    sTree (mulTH ds (subTH a0 a1) (subTH b0 b1)) fun pm =>
    .n2 (div2TH (addTH pp pm)) (div2TH (subTH pp pm))
  | 3 :: ds, .n3 a0 a1 a2, .n3 b0 b1 b2 =>
    sTree (subTH a0 a2) fun u0 => sTree (subTH a1 a2) fun u1 =>
    sTree (subTH b0 b2) fun v0 => sTree (subTH b1 b2) fun v1 =>
    sTree (mulTH ds u0 v0) fun m0 => sTree (mulTH ds u1 v1) fun m1 =>
    let m2 := mulTH ds (addTH u0 u1) (addTH v0 v1)
    let ps := mulTH ds (addTH (addTH a0 a1) a2) (addTH (addTH b0 b1) b2)
    sTree (subTH m0 m1) fun d0 =>
    sTree (subTH (subTH m2 m0) (addTH m1 m1)) fun d1 =>
    sTree (div3TH (subTH (subTH ps d0) d1)) fun c2 =>
    .n3 (addTH c2 d0) (addTH c2 d1) c2
  | 4 :: ds, .n4 a0 a1 a2 a3, .n4 b0 b1 b2 b3 =>
    sTree (addTH a0 a2) fun ea => sTree (addTH a1 a3) fun oa =>
    sTree (addTH b0 b2) fun eb => sTree (addTH b1 b3) fun ob =>
    sTree (mulTH ds (addTH ea oa) (addTH eb ob)) fun ep =>
    sTree (mulTH ds (subTH ea oa) (subTH eb ob)) fun em =>
    sTree (div2TH (addTH ep em)) fun s0 => sTree (div2TH (subTH ep em)) fun s1 =>
    sTree (subTH a0 a2) fun u0 => sTree (subTH a1 a3) fun u1 =>
    sTree (subTH b0 b2) fun v0 => sTree (subTH b1 b3) fun v1 =>
    sTree (mulTH ds u0 v0) fun m0 => sTree (mulTH ds u1 v1) fun m1 =>
    let m2 := mulTH ds (addTH u0 u1) (addTH v0 v1)
    sTree (subTH m0 m1) fun d0 => sTree (subTH (subTH m2 m0) m1) fun d1 =>
    .n4 (div2TH (addTH s0 d0)) (div2TH (addTH s1 d1)) (div2TH (subTH s0 d0)) (div2TH (subTH s1 d1))
  | _, a, _ => a

def sqTH : List ℕ → STree → STree
  | [], .leaf a => sSigned (mulSH a a) fun r => .leaf r
  | 2 :: ds, .n2 a0 a1 =>
    sTree (sqTH ds (addTH a0 a1)) fun pp =>
    sTree (sqTH ds (subTH a0 a1)) fun pm =>
    .n2 (div2TH (addTH pp pm)) (div2TH (subTH pp pm))
  | 3 :: ds, .n3 a0 a1 a2 =>
    sTree (subTH a0 a2) fun u0 => sTree (subTH a1 a2) fun u1 =>
    sTree (sqTH ds u0) fun m0 => sTree (sqTH ds u1) fun m1 =>
    let m2 := sqTH ds (addTH u0 u1)
    let ps := sqTH ds (addTH (addTH a0 a1) a2)
    sTree (subTH m0 m1) fun d0 =>
    sTree (subTH (subTH m2 m0) (addTH m1 m1)) fun d1 =>
    sTree (div3TH (subTH (subTH ps d0) d1)) fun c2 =>
    .n3 (addTH c2 d0) (addTH c2 d1) c2
  | 4 :: ds, .n4 a0 a1 a2 a3 =>
    sTree (addTH a0 a2) fun ea => sTree (addTH a1 a3) fun oa =>
    sTree (sqTH ds (addTH ea oa)) fun ep => sTree (sqTH ds (subTH ea oa)) fun em =>
    sTree (div2TH (addTH ep em)) fun s0 => sTree (div2TH (subTH ep em)) fun s1 =>
    sTree (subTH a0 a2) fun u0 => sTree (subTH a1 a3) fun u1 =>
    sTree (sqTH ds u0) fun m0 => sTree (sqTH ds u1) fun m1 =>
    let m2 := sqTH ds (addTH u0 u1)
    sTree (subTH m0 m1) fun d0 => sTree (subTH (subTH m2 m0) m1) fun d1 =>
    .n4 (div2TH (addTH s0 d0)) (div2TH (addTH s1 d1)) (div2TH (subTH s0 d0)) (div2TH (subTH s1 d1))
  | _, a => a

def joinBlocksH (S : ℕ) : ℕ → List ℕ → ℕ
  | 0, xs => xs.headD 0
  | fuel + 1, xs =>
    Bool.rec
      (let k := Nat.div xs.length 2
       Nat.add (joinBlocksH S fuel (xs.take k)) (Nat.shiftLeft (joinBlocksH S fuel (xs.drop k)) (Nat.mul S k)))
      (xs.headD 0)
      (Nat.ble xs.length 1)

def buildSTreeH (S : ℕ) : List ℕ → List (List ℕ) → STree
  | [], xs =>
    match xs with
    | [x] => Bmor10797aConv.strictN (joinBlocksH S (Nat.add (Nat.log2 x.length) 2) x) fun v => .leaf ⟨false, v⟩
    | _ => .leaf ⟨false, 0⟩
  | 2 :: ds, xs =>
    let k := Nat.div xs.length 2
    .n2 (buildSTreeH S ds (xs.take k)) (buildSTreeH S ds (xs.drop k))
  | 3 :: ds, xs =>
    let k := Nat.div xs.length 3
    .n3 (buildSTreeH S ds (xs.take k)) (buildSTreeH S ds ((xs.drop k).take k)) (buildSTreeH S ds (xs.drop (Nat.mul 2 k)))
  | 4 :: ds, xs =>
    let k := Nat.div xs.length 4
    .n4 (buildSTreeH S ds (xs.take k)) (buildSTreeH S ds ((xs.drop k).take k))
        (buildSTreeH S ds ((xs.drop (Nat.mul 2 k)).take k)) (buildSTreeH S ds (xs.drop (Nat.mul 3 k)))
  | _, _ => .leaf ⟨false, 0⟩

def extractTreeH (S nMask : ℕ) : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | fuel + 1, word, cnt =>
    Bool.rec
      (Bool.rec
        (let half := Nat.div cnt 2
         let rem := Nat.sub cnt half
         let sh := Nat.mul S half
         Bmor10797aConv.strictN (Nat.land word (Nat.sub (Nat.shiftLeft 1 sh) 1)) fun lw =>
         Bmor10797aConv.strictN (Nat.shiftRight word sh) fun hw =>
         extractTreeH S nMask fuel lw half ++ extractTreeH S nMask fuel hw rem)
        (Bmor10797aConv.strictN (Nat.land word nMask) fun v => [v])
        (Nat.beq cnt 1))
      []
      (Nat.beq cnt 0)

def unpackCycListH (S nMask h fuel : ℕ) : List ℕ → List ℕ
  | [] => []
  | w :: ws => Bmor10797aConv.strictN w fun w' => extractTreeH S nMask fuel w' h ++ unpackCycListH S nMask h fuel ws

def runSq21H (dims : List ℕ) (h S lenOut : ℕ) (vL : List ℕ) : List ℕ :=
  let fullDims := dims ++ [2]
  let nLeaves := Nat.div vL.length h
  let tL := buildSTreeH S fullDims (takeChunks h nLeaves vL)
  let prod := sqTH fullDims tL
  let cycShift := Nat.mul h S
  let cm := Nat.sub (Nat.shiftLeft 1 cycShift) 1
  let om := Nat.sub (Nat.shiftLeft 1 (Nat.mul 21 lenOut)) 1
  unpackCycListH S om h (Nat.add (Nat.log2 h) 2) (unwrapLeaves cycShift cm prod)

def runCyc21H (dims : List ℕ) (h S lenOut : ℕ) (vL vR : List ℕ) : List ℕ :=
  let fullDims := dims ++ [2]
  let nLeaves := Nat.div vL.length h
  let tL := buildSTreeH S fullDims (takeChunks h nLeaves vL)
  let tR := buildSTreeH S fullDims (takeChunks h nLeaves vR)
  let prod := mulTH fullDims tL tR
  let cycShift := Nat.mul h S
  let cm := Nat.sub (Nat.shiftLeft 1 cycShift) 1
  let om := Nat.sub (Nat.shiftLeft 1 (Nat.mul 21 lenOut)) 1
  unpackCycListH S om h (Nat.add (Nat.log2 h) 2) (unwrapLeaves cycShift cm prod)

def truncVec21H (lenOut : ℕ) (xs : List ℕ) : List ℕ :=
  let m := Nat.sub (Nat.shiftLeft 1 (Nat.mul 21 lenOut)) 1
  xs.map fun x => Nat.land x m

def applyWidenPure : List (ℕ × ℕ × ℕ) → ℕ → ℕ
  | [], z => z
  | (m0, m1, sh) :: rest, z =>
    applyWidenPure rest (Nat.add (Nat.land z m0) (Nat.shiftLeft (Nat.land z m1) sh))

def checkWordMaskPure (mask : ℕ) : List ℕ → Bool
  | [] => true
  | z :: zs => Bool.rec false (checkWordMaskPure mask zs) (Nat.beq (Nat.land z mask) z)

def foldPQPure63 (mCol63 B63m1 B63m1Sq z : ℕ) : ℕ × ℕ :=
  let c0 := Nat.land z mCol63
  let c1 := Nat.land (Nat.shiftRight z 21) mCol63
  let c2 := Nat.land (Nat.shiftRight z 42) mCol63
  let sMod := Nat.mod (Nat.add (Nat.add c0 c1) c2) B63m1Sq
  let rMod := Nat.mod (Nat.add c1 (Nat.mul 2 c2)) B63m1
  (Nat.mod sMod B63m1, Nat.add (Nat.mul 3 (Nat.div sMod B63m1)) rMod)

def mkSlicePure (mW b29 w2 w3 w4 w5 w6 w7 : ℕ) : ℕ × ℕ :=
  let x2 := Nat.land w2 mW
  let x3 := Nat.land w3 mW
  let x4 := Nat.land w4 mW
  let x5 := Nat.land w5 mW
  let x6 := Nat.land w6 mW
  let x7 := Nat.land w7 mW
  let ev := Nat.add (Nat.add (Nat.mul 6 x2) (Nat.mul 3 x4)) (Nat.mul 2 x6)
  let od := Nat.add (Nat.add (Nat.mul 35 x3) (Nat.mul 21 x5)) (Nat.mul 15 x7)
  (Nat.sub (Nat.add b29 (Nat.mul 4 od)) (Nat.mul 35 ev),
   Nat.add (Nat.add (Nat.add x2 x3) (Nat.add x4 x5)) (Nat.add x6 x7))

def evalBranchPure (isLo : Bool) (ctx : S3BCtx21) (salt pref w2 w3 w4 w5 w6 w7 : ℕ) : ℕ :=
  let p0 := mkSlicePure ctx.mW_w1_63 ctx.b29_63 w2 w3 w4 w5 w6 w7
  let w2_1 := Nat.shiftRight w2 21
  let w3_1 := Nat.shiftRight w3 21
  let w4_1 := Nat.shiftRight w4 21
  let w5_1 := Nat.shiftRight w5 21
  let w6_1 := Nat.shiftRight w6 21
  let w7_1 := Nat.shiftRight w7 21
  let p1 := mkSlicePure ctx.mW_w1_63 ctx.b29_63 w2_1 w3_1 w4_1 w5_1 w6_1 w7_1
  let p2 := mkSlicePure ctx.mW_w1_63 ctx.b29_63
    (Nat.shiftRight w2_1 21) (Nat.shiftRight w3_1 21) (Nat.shiftRight w4_1 21)
    (Nat.shiftRight w5_1 21) (Nat.shiftRight w6_1 21) (Nat.shiftRight w7_1 21)
  let a0 := p0.1
  let a1 := p1.1
  let a2 := p2.1
  let aSum := Nat.add (Nat.add a0 a1) a2
  let s420 := Nat.mul 420 (Nat.add (Nat.add p0.2 p1.2) p2.2)
  let cSum := Bool.rec s420 (Nat.sub (Nat.mul 3 ctx.b32_63) s420) isLo
  let bm := bitMulNF salt aSum ctx.bmsK1_63
  let blk63 := Nat.add (Nat.add (Nat.add (Nat.mul ctx.winBase aSum) (Nat.add a1 (Nat.mul 2 a2))) cSum) (Nat.mul 3 bm)
  let blk81 := applyWidenPure ctx.wMasks63_81 blk63
  Nat.add (Nat.mul ctx.oW1 pref) (Nat.land (Nat.mul blk81 ctx.oW1) ctx.mW81)

def checkResPure (ctx : S3BCtx21) (salt t1 t2 t3 t4 t5 t6 t7 : ℕ) : Bool :=
  let pq1 := foldPQPure63 ctx.mCol63 ctx.B63m1 ctx.B63m1Sq t1
  let pq2 := foldPQPure63 ctx.mCol63 ctx.B63m1 ctx.B63m1Sq (Nat.land t2 ctx.mPref2)
  let pq3 := foldPQPure63 ctx.mCol63 ctx.B63m1 ctx.B63m1Sq (Nat.land t3 ctx.mPref3)
  let pq4 := foldPQPure63 ctx.mCol63 ctx.B63m1 ctx.B63m1Sq (Nat.land t4 ctx.mPref4)
  let pq5 := foldPQPure63 ctx.mCol63 ctx.B63m1 ctx.B63m1Sq (Nat.land t5 ctx.mPref5)
  let pq6 := foldPQPure63 ctx.mCol63 ctx.B63m1 ctx.B63m1Sq (Nat.land t6 ctx.mPref6)
  let p1 := pq1.1; let q1 := pq1.2
  let p2 := pq2.1; let q2 := pq2.2
  let p3 := pq3.1; let q3 := pq3.2
  let p4 := pq4.1; let q4 := pq4.2
  let p5 := pq5.1; let q5 := pq5.2
  let p6 := pq6.1; let q6 := pq6.2
  let Q1 := Nat.add (Nat.mul ctx.off p1) q1
  let Q2 := Nat.add (Nat.mul (Nat.mul 2 ctx.off) p2) q2
  let Q3 := Nat.add (Nat.mul (Nat.mul 3 ctx.off) p3) q3
  let Q4 := Nat.add (Nat.mul (Nat.mul 4 ctx.off) p4) q4
  let Q5 := Nat.add (Nat.mul (Nat.mul 5 ctx.off) p5) q5
  let Q6 := Nat.add (Nat.mul (Nat.mul 6 ctx.off) p6) q6
  let U1_p := Nat.add Q1 p1
  let U2_p := Nat.add Q2 (Nat.mul 2 p2)
  let U3_p := Nat.add Q3 (Nat.mul 3 p3)
  let U4_p := Nat.add Q4 (Nat.mul 4 p4)
  let U5_p := Nat.add Q5 (Nat.mul 5 p5)
  let U6_p := Nat.add Q6 (Nat.mul 6 p6)
  let t2Tail := Nat.shiftRight t2 (Nat.mul 21 (Nat.sub ctx.pref2 2))
  let t3Tail := Nat.shiftRight t3 (Nat.mul 21 (Nat.sub ctx.pref3 3))
  let t4Tail := Nat.shiftRight t4 (Nat.mul 21 (Nat.sub ctx.pref4 4))
  let t5Tail := Nat.shiftRight t5 (Nat.mul 21 (Nat.sub ctx.pref5 5))
  let t6Tail := Nat.shiftRight t6 (Nat.mul 21 (Nat.sub ctx.pref6 6))
  let L2_p := Nat.sub Q2 (tailQ21 (Nat.sub ctx.winBase 2) 2 t2Tail)
  let L3_p := Nat.sub Q3 (tailQ21 (Nat.sub ctx.winBase 3) 3 t3Tail)
  let L4_p := Nat.sub Q4 (tailQ21 (Nat.sub ctx.winBase 4) 4 t4Tail)
  let L5_p := Nat.sub Q5 (tailQ21 (Nat.sub ctx.winBase 5) 5 t5Tail)
  let L6_p := Nat.sub Q6 (tailQ21 (Nat.sub ctx.winBase 6) 6 t6Tail)
  let posPrefLo := Nat.add (Nat.add B_ref (Nat.mul 420 Q1)) (Nat.add (Nat.mul 140 L3_p) (Nat.mul 84 L5_p))
  let negPrefLo := Nat.add (Nat.mul 210 U2_p) (Nat.add (Nat.mul 105 U4_p) (Nat.mul 70 U6_p))
  let posPrefHi := Nat.add (Nat.add B_ref (Nat.mul 420 U1_p)) (Nat.add (Nat.mul 140 U3_p) (Nat.mul 84 U5_p))
  let negPrefHi := Nat.add (Nat.mul 210 L2_p) (Nat.add (Nat.mul 105 L4_p) (Nat.mul 70 L6_p))
  Bool.rec
    false
    (let prefLo := Nat.sub posPrefLo negPrefLo
     let prefHi := Nat.sub posPrefHi negPrefHi
     Bool.rec
       false
       (let s3 := Nat.add (Nat.add salt (Nat.shiftLeft salt 21)) (Nat.shiftLeft salt 42)
        let w2u := Nat.add s3 (Nat.shiftLeft (Nat.shiftRight t2Tail 42) 63)
        let w2s := Nat.add s3 (Nat.shiftLeft (Nat.land t2Tail ctx.mWin) 63)
        let w3u := Nat.add s3 (Nat.shiftLeft (Nat.shiftRight t3Tail 63) 63)
        let w3s := Nat.add s3 (Nat.shiftLeft (Nat.land t3Tail ctx.mWin) 63)
        let w4u := Nat.add s3 (Nat.shiftLeft (Nat.shiftRight t4Tail 84) 63)
        let w4s := Nat.add s3 (Nat.shiftLeft (Nat.land t4Tail ctx.mWin) 63)
        let w5u := Nat.add s3 (Nat.shiftLeft (Nat.shiftRight t5Tail 105) 63)
        let w5s := Nat.add s3 (Nat.shiftLeft (Nat.land t5Tail ctx.mWin) 63)
        let w6u := Nat.add s3 (Nat.shiftLeft (Nat.shiftRight t6Tail 126) 63)
        let w6s := Nat.add s3 (Nat.shiftLeft (Nat.land t6Tail ctx.mWin) 63)
        let w7u := Nat.add s3 (Nat.shiftLeft t7 (Nat.add 63 (Nat.mul 21 ctx.sh7)))
        let w7s := Nat.add s3 (Nat.shiftLeft (Nat.land t7 ctx.mT7s) (Nat.add 63 (Nat.mul 21 (Nat.add ctx.sh7 7))))
        let vLo2 := evalBranchPure true ctx salt prefLo w2u w3s w4u w5s w6u w7s
        let vHi2 := evalBranchPure false ctx salt prefHi w2s w3u w4s w5u w6s w7u
        let aSalt := Nat.mul 3 (Nat.sub B_A (Nat.mul 101 salt))
        let kLo := Nat.add (Nat.add (Nat.mul (Nat.add ctx.winBase 1) aSalt) (Nat.mul 3 (Nat.sub B_C (Nat.mul 2520 salt)))) (Nat.mul 3 salt)
        let kHi := Nat.add (Nat.add (Nat.mul (Nat.add ctx.winBase 1) aSalt) (Nat.mul 3 (Nat.mul 2520 salt))) (Nat.mul 3 salt)
        allLeW ctx.oWhi1 (Nat.add ctx.refLo2Sh (Nat.mul ctx.oW1 kLo)) vLo2 &&
        allLeW ctx.oWhi1 vHi2 (Nat.add ctx.refHi2Sh (Nat.mul ctx.oW1 kHi)))
       (Nat.blt prefLo (Nat.shiftLeft 1 72) && Nat.blt prefHi (Nat.shiftLeft 1 72)))
    (Nat.ble negPrefLo posPrefLo && Nat.ble negPrefHi posPrefHi)

def loopPure (ctx : S3BCtx21) (salt : ℕ) :
    List ℕ → List ℕ → List ℕ → List ℕ → List ℕ → List ℕ → List ℕ → Bool
  | [], [], [], [], [], [], [] => true
  | t1 :: r1, t2 :: r2, t3 :: r3, t4 :: r4, t5 :: r5, t6 :: r6, t7 :: r7 =>
    Bool.rec false (loopPure ctx (Nat.add salt 1) r1 r2 r3 r4 r5 r6 r7)
      (checkResPure ctx salt t1 t2 t3 t4 t5 t6 t7)
  | _, _, _, _, _, _, _ => false

def sumDigitsPureAux (mCol B63m1 : ℕ) : List ℕ → ℕ → ℕ
  | [], acc => acc
  | z :: zs, acc =>
    let s3 := Nat.add (Nat.add (Nat.land z mCol) (Nat.land (Nat.shiftRight z 21) mCol))
      (Nat.land (Nat.shiftRight z 42) mCol)
    sumDigitsPureAux mCol B63m1 zs (Nat.add acc (Nat.mod s3 B63m1))

def hdrPure (b : BucketCfg) (m : ModCfg21) (T1 T2 T3 T4 T5 T6 T7 : List ℕ) : Bool :=
  let winLen := Nat.mul 3 m.mBlk
  let len2 := Nat.add (Nat.sub m.winBase (Nat.mul 2 b.off)) winLen
  let len3 := Nat.add (Nat.sub m.winBase (Nat.mul 3 b.off)) winLen
  let len4 := Nat.add (Nat.sub m.winBase (Nat.mul 4 b.off)) winLen
  let len5 := Nat.add (Nat.sub m.winBase (Nat.mul 5 b.off)) winLen
  let len6 := Nat.add (Nat.sub m.winBase (Nat.mul 6 b.off)) winLen
  let len7 := Nat.sub winLen (Nat.sub (Nat.mul 7 b.off) m.winBase)
  let nCol63 := Nat.div (Nat.add (Nat.max b.lenB len2) 2) 3
  let s1 := T1.foldl Nat.add 0
  let s1w := Bmor10797aConv.widenWord 21 80 (Nat.add (Nat.log2 b.lenB) 1) s1
  let s2w := sMulStep80 s1w s1w (Nat.min b.lenB len2) (Nat.min b.lenB len2) len2
  let s3w := sMulStep80 s2w s1w (Nat.min len2 len3) (Nat.min b.lenB len3) len3
  let s4w := sMulStep80 s2w s2w (Nat.min len2 len4) (Nat.min len2 len4) len4
  let s5w := sMulStep80 s4w s1w (Nat.min len4 len5) (Nat.min b.lenB len5) len5
  let s6w := sMulStep80 s5w s1w (Nat.min len5 len6) (Nat.min b.lenB len6) len6
  let s7w := sMulStep80 s6w s1w (Nat.min len6 len7) (Nat.min b.lenB len7) len7
  let m80_2 := Nat.mul (fastOnes 80 len2) (Nat.sub (2 ^ 27) 1)
  let mCol63 := Nat.mul (fastOnes 63 nCol63) (Nat.sub (2 ^ 21) 1)
  let B63m1 := Nat.sub (2 ^ 63) 1
  let B80m1 := Nat.sub (2 ^ 80) 1
  let m21_2 := Nat.mul (fastOnes 21 len2) (Nat.sub (2 ^ 20) 1)
  Nat.beq (Nat.land s2w m80_2) s2w &&
  Nat.beq (Nat.land s3w (Nat.shiftRight m80_2 (Nat.mul 80 (Nat.sub len2 len3)))) s3w &&
  Nat.beq (Nat.land s4w (Nat.shiftRight m80_2 (Nat.mul 80 (Nat.sub len2 len4)))) s4w &&
  Nat.beq (Nat.land s5w (Nat.shiftRight m80_2 (Nat.mul 80 (Nat.sub len2 len5)))) s5w &&
  Nat.beq (Nat.land s6w (Nat.shiftRight m80_2 (Nat.mul 80 (Nat.sub len2 len6)))) s6w &&
  Nat.beq (Nat.land s7w (Nat.shiftRight m80_2 (Nat.mul 80 (Nat.sub len2 len7)))) s7w &&
  Nat.beq (sumDigitsPureAux mCol63 B63m1 T2 0) (Nat.mod s2w B80m1) &&
  Nat.beq (sumDigitsPureAux mCol63 B63m1 T3 0) (Nat.mod s3w B80m1) &&
  Nat.beq (sumDigitsPureAux mCol63 B63m1 T4 0) (Nat.mod s4w B80m1) &&
  Nat.beq (sumDigitsPureAux mCol63 B63m1 T5 0) (Nat.mod s5w B80m1) &&
  Nat.beq (sumDigitsPureAux mCol63 B63m1 T6 0) (Nat.mod s6w B80m1) &&
  Nat.beq (sumDigitsPureAux mCol63 B63m1 T7 0) (Nat.mod s7w B80m1) &&
  checkWordMaskPure m21_2 T2 &&
  checkWordMaskPure (Nat.shiftRight m21_2 (Nat.mul 21 (Nat.sub len2 len5))) T5 &&
  checkWordMaskPure (Nat.shiftRight m21_2 (Nat.mul 21 (Nat.sub len2 len6))) T6 &&
  checkWordMaskPure (Nat.shiftRight m21_2 (Nat.mul 21 (Nat.sub len2 len7))) T7

def verifyModStagedV4_1042 (loBound : ℕ) (b : BucketCfg) (dLogWord : ℕ) (ewinTiles : List ℕ)
    (m : ModCfg21) (modGroups : List ℕ) (modSlots : List (ℕ × ℕ))
    (T1 T2 T3 T4 T5 T6 T7 : List ℕ) : Bool :=
  let st := buildModRefZones1042 loBound b dLogWord ewinTiles m
  let len2 := Nat.add (Nat.sub m.winBase (Nat.mul 2 b.off)) (Nat.mul 3 m.mBlk)
  let len7s := Nat.sub (Nat.sub (Nat.mul 3 m.mBlk) (Nat.sub (Nat.mul 7 b.off) m.winBase)) 7
  let nCol63 := Nat.div (Nat.add (Nat.max b.lenB len2) 2) 3
  let ctx := mkModS3BCtx21 b.off nCol63 m len7s st
  Bool.rec
    false
    (hdrPure b m T1 T2 T3 T4 T5 T6 T7 && loopPure ctx 1 T1 T2 T3 T4 T5 T6 T7)
    (verifyMod21Meta b m modGroups modSlots && st.ok)

end Conjectures.Goldbach.BmorPsiPerQSmall
end
