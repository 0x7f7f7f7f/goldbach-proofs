import Conjectures.SierksmaTverberg.FourDimElevenThreeParts.Nine.PhaseBasis

namespace ElevenGeom.Phase.Pack.Compact
open Coef

def width (b n : ℕ) := if n < b then 3^n else 3^b * 2^(n-b)

def smallAtom (b z : ℕ) : ℕ → ℕ
  | 0 => 2
  | n+1 =>
    let x := smallAtom b z n
    let y := 2*x
    let m := width b n
    let a := (3*2^n)*ones m-x
    let s := 32*m
    if n < b then
      if trit z n = 0 then combine y a a s
      else if trit z n = 1 then combine a y a s
      else combine a a y s
    else
      (if trit z n = 1 then y else a) + ((if trit z n = 2 then y else a) <<< s)

def flats (b t : ℕ) := t * ones (width b 9)
def gramWord (b z : ℕ) := flats b 1024 + smallAtom b z 9 - smallAtom b (invCode z) 9

def mini (b d i : ℕ) := force ((d >>> (18*i)) % 262144) (gramWord b)
def wterm (b x y : ℕ) :=
  if y = 0 then 0 else (y >>> 1) * (if y % 2=1 then flats b 2048-x else x)
def fold (b a bits w d : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => fold b a bits w d n + wterm b (mini b d n) (coefficient a bits w n)

def repeatBlock (x y : ℕ) : ℕ → ℕ
  | 0 => x
  | n+1 =>
    let r := repeatBlock x y n
    r ||| (r <<< (y <<< n))
def zones (w t : ℕ) := repeatBlock ((1 <<< w)-1) (3*w) t
def gapMask (w r l : ℕ) := zones ((2*w) <<< l) (r-1-l)
def spreadPairs (w r v : ℕ) : ℕ → ℕ
  | 0 => v
  | n+1 =>
    let x := spreadPairs w r v n
    let lo := x &&& gapMask w r (r-1-n)
    lo ||| ((x ^^^ lo) <<< (w <<< (r-1-n)))

def insertZero (u x : ℕ) :=
  let w := 32*3^u
  let r := 8-u
  let y := spreadPairs w r x r
  let m := zones w r
  let z := (flat 100663296 &&& m) - (y &&& m) - ((y >>> w) &&& m)
  (y <<< w) ||| z

def grow (b x : ℕ) : ℕ → ℕ
  | 0 => x
  | n+1 => insertZero (b+n) (grow b x n)

def finishSmall (b d m bits w a : ℕ) :=
  let raw := fold b a bits w d (27+m) + flats b (33554432-1024*norm a bits w (27+m))
  grow b raw (9-b)

def reconstructSmall (b d m p bits steps i w : ℕ) :=
  let y := initial d p bits w i m
  let a := 23*accumulate d y steps + fill 8192
  force a (finishSmall b d m bits w)

def make (b d m p bits steps e : ℕ) (j : N) (t : K) :=
  let i := 3*j.val + t.val
  force ((e >>> (bits*m*i)) % (1 <<< (bits*m))) (reconstructSmall b d m p bits steps i)

def runSlim (b k d m p bits steps e z u : ℕ) :=
  let P := Inventory.raw 9 (Inventory.fetch 9 k)
  let w := make b d m p bits steps e
  allTests w && payCheck w z u && Fast.active P w z u

end ElevenGeom.Phase.Pack.Compact

namespace ElevenGeom.Phase.Pack.Braid
open Coef Compact

def tape (n : ℕ) := ((1:ℕ) <<< n) - 1

def mask (b r i : ℕ) := repeatBlock (tape (b <<< i)) (b <<< (i+1)) (r-i-1)
def swapIndex (b r i j x : ℕ) :=
  let d := b * ((1 <<< j) - (1 <<< i))
  let m := (mask b r i <<< (b <<< i)) &&& mask b r j
  let a := ((x >>> d) ^^^ x) &&& m
  x ^^^ a ^^^ (a <<< d)

def turn5 (b x : ℕ) :=
  let a := swapIndex b 10 0 5 x
  let c := swapIndex b 10 1 6 a
  let d := swapIndex b 10 2 7 c
  let e := swapIndex b 10 3 8 d
  swapIndex b 10 4 9 e

def turn14 (x : ℕ) :=
  let x := swapIndex 32 14 0 4 x
  let x := swapIndex 32 14 1 3 x
  let x := swapIndex 32 14 5 13 x
  let x := swapIndex 32 14 6 12 x
  let x := swapIndex 32 14 7 11 x
  let x := swapIndex 32 14 8 10 x
  let x := swapIndex 32 14 0 13 x
  let x := swapIndex 32 14 1 12 x
  let x := swapIndex 32 14 2 11 x
  let x := swapIndex 32 14 3 10 x
  let x := swapIndex 32 14 4 9 x
  let x := swapIndex 32 14 5 8 x
  swapIndex 32 14 6 7 x

def shrink (x : ℕ) : ℕ → ℕ
  | 0 => x
  | n+1 =>
    let y := shrink x n
    let a := y &&& mask 52 10 n
    a ||| ((y ^^^ a) >>> (20 <<< n))

def widen (b x : ℕ) : ℕ → ℕ
  | 0 => x
  | n+1 =>
    let y := widen b x n
    let l := 9-n
    let a := y &&& repeatBlock (tape (b <<< l)) (32 <<< (l+1)) n
    a ||| ((y ^^^ a) <<< ((32-b) <<< l))

def extension (e m bits chunk : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 =>
    let a := (e >>> ((m*n+32*chunk)*bits)) &&& tape (32*bits)
    extension e m bits chunk n + (a <<< (32*bits*n))

def extras (e m bits chunk : ℕ) :=
  let x := widen bits (turn5 bits (extension e m bits chunk 27)) 10
  let y := (x >>> 1) &&& (1023*ones 1024)
  let neg := (x &&& ones 1024) * 1023
  5888*ones 1024 + y - 2*(y &&& neg)

def recoverRow (d m p bits steps e i : ℕ) :=
  let w := (e >>> (bits*m*i)) % (1 <<< (bits*m))
  let y := initial d p bits w i m
  let a := 23*accumulate d y steps + fill 8192
  (a >>> 14) &&& fill 16383

def packedRows (d m p bits steps e : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 =>
    packedRows d m p bits steps e n + (recoverRow d m p bits steps e n <<< (1664*n))

def origins (d m p bits steps e : ℕ) :=
  shrink (turn5 52 (packedRows d m p bits steps e 27)) 10

def col (d m p bits steps e i : ℕ) :=
  if i < 27 then
    ((origins d m p bits steps e >>> (1024*i)) &&& tape 864) + ((5888*ones 5) <<< 864)
  else (extras e m bits ((i-27)/32) >>> (1024*((i-27) % 32))) &&& tape 1024

def halo (n : ℕ) := repeatBlock 1 1024 n
def ofWord (z : ℕ) : ℕ → ℕ
  | 0 => 2
  | n+1 =>
    let x := ofWord z n
    let y := 2*x
    let a := (3*2^n)*halo n - x
    (if trit z n = 1 then y else a) +
      ((if trit z n = 2 then y else a) <<< (1024 <<< n))

def atomB (z : ℕ) :=
  1024*halo 9 + ofWord z 9 - ofWord (invCode z) 9

def atomAt (d i : ℕ) := force ((d >>> (18*i)) % 262144) atomB

def vectorSum (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => vectorSum f n + f n

def joint (d m p bits steps e : ℕ) :=
  let x := col d m p bits steps e
  let y := atomAt d
  let n := 27+m
  let mass := vectorSum (fun i => x i * y i) n
  let prior := (33554432+n*5888*1024) * ones 16384
  let slope := (5888*ones 32)*vectorSum y n
  let off := (1024*halo 9)*vectorSum x n
  turn14 (mass + prior - slope - off)

def low (d m p bits steps e i : ℕ) :=
  (joint d m p bits steps e >>> (16384*i)) &&& tape 16384

def make (d m p bits steps e : ℕ) (j : N) (t : K) :=
  grow 0 (low d m p bits steps e (3*j.val+t.val)) 9

def run (k d m p bits steps e z u : ℕ) :=
  let P := Inventory.raw 9 (Inventory.fetch 9 k)
  let w := make d m p bits steps e
  allTests w && payCheck w z u && Fast.active P w z u

end ElevenGeom.Phase.Pack.Braid

namespace ElevenGeom.Phase.Pack.Smart
open Coef Braid Compact

def prior (m bits : ℕ) := 1 <<< (bits-1)
def laneUnit (w m : ℕ) := tape (w*m) / tape w

def posWeights (m bits w : ℕ) :=
  let u := laneUnit bits m
  let r := prior m bits
  let mag := (w >>> 1) &&& (u*(r-1))
  r*u + mag - 2 * (mag &&& ((w &&& u)*(r-1)))

def expanded (m bits w : ℕ) :=
  (posWeights m bits w * laneUnit (1664-bits) m) &&& (laneUnit 1664 m * tape bits)

def blocks (d m : ℕ) :=
  Coef.stack (fun i => basis d (27+i)) m

def columns (d m : ℕ) :=
  Braid.vectorSum (fun i => basis d (27+i)) m

def initRow (d p bits w i m : ℕ) :=
  let init := start p i
  if m=0 then init else
    let a := expanded m bits w
    let r := prior m bits
    let s := a % tape 1664
    let x := ((a * blocks d m) >>> (1664*(m-1))) &&& rowMask
    init + r * columns d m + fill (1024*s) - x - fill (1024*r*m)

def obtainRow (d m p bits steps e i : ℕ) :=
  let w := (e >>> (bits*m*i)) % (1 <<< (bits*m))
  let y := initRow d p bits w i m
  let a := 23*accumulate d y steps + fill 8192
  (a >>> 14) &&& fill 16383

def packRows (d m p bits steps e : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 =>
    packRows d m p bits steps e n + (obtainRow d m p bits steps e n <<< (1664*n))

def first (d m p bits steps e : ℕ) :=
  shrink (turn5 52 (packRows d m p bits steps e 27)) 10

def entry (d m p bits steps e i : ℕ) :=
  if i < 27 then
    ((first d m p bits steps e >>> (1024*i)) &&& tape 864) + ((5888*ones 5) <<< 864)
  else (extras e m bits ((i-27)/32) >>> (1024*((i-27) % 32))) &&& tape 1024

def jointS (d m p bits steps e : ℕ) :=
  let x := entry d m p bits steps e
  let y := atomAt d
  let n := 27+m
  let mass := vectorSum (fun i => x i * y i) n
  let prior := (33554432+n*5888*1024) * ones 16384
  let slope := (5888*ones 32)*vectorSum y n
  let off := (1024*halo 9)*vectorSum x n
  turn14 (mass + prior - slope - off)

def atS (d m p bits steps e i : ℕ) :=
  (jointS d m p bits steps e >>> (16384*i)) &&& tape 16384

def makeS (d m p bits steps e : ℕ) (j : N) (t : K) :=
  grow 0 (atS d m p bits steps e (3*j.val+t.val)) 9

def runS (k d m p bits steps e z u : ℕ) :=
  let P := Inventory.raw 9 (Inventory.fetch 9 k)
  let w := makeS d m p bits steps e
  allTests w && payCheck w z u && Fast.active P w z u

end ElevenGeom.Phase.Pack.Smart

namespace ElevenGeom.Phase.Pack.Transform
open Coef Compact Braid Smart

def locT (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => locT d n + trit d n * 3^n

def contribution (l x z : ℕ) :=
  let y := ofWord z l
  let base := (1:ℕ) <<< l
  (33554432+5888*base)*ones (32*base) + x*y -
    (5888*ones 32)*y - (base * halo l)*x

def place (l z : ℕ) := (locT (z >>> (2*l)) (9-l)) <<< (10+l)

def abscissa (d i : ℕ) := (d >>> (18*i)) % 262144

def scatter (l d : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 33554432*ones ((32 <<< l)*3^(9-l))
  | n+1 =>
    let z := abscissa d n
    let a := place l z
    let x := contribution l (f n) z
    scatter l d f n + (x <<< a) - ((33554432*ones (32 <<< l)) <<< a)

def project (l : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | n+1,x =>
    let block := (1024 <<< l) * 3^n
    let size := 1024 <<< (l+n)
    let a := project l n (x &&& tape block)
    let b := project l n ((x >>> block) &&& tape block)
    let c := project l n (x >>> (block+block))
    let offset := 33554432 * ones (32 <<< (l+n))
    let p := offset + 2*b - a - c
    let q := offset + 2*c - a - b
    p + (q <<< size)

def mirrorCols (x : ℕ) : ℕ → ℕ
  | 0 => x
  | n+1 =>
    let y := mirrorCols x n
    let a := y &&& Braid.mask 1024 9 n
    (a <<< (1024 <<< n)) ||| ((y ^^^ a) >>> (1024 <<< n))

def surface (l d m p bits steps e : ℕ) :=
  let x := scatter l d (entry d m p bits steps e) (27+m)
  let y := project l (9-l) x
  turn14 (33554432 * ones 16384 + y - mirrorCols y 9)

def makeT (l d m p bits steps e : ℕ) (j : N) (t : K) :=
  let i := 3*j.val+t.val
  grow 0 ((surface l d m p bits steps e >>> (16384*i)) &&& tape 16384) 9

def runT (l k d m p bits steps e z u : ℕ) :=
  let P := Inventory.raw 9 (Inventory.fetch 9 k)
  let w := makeT l d m p bits steps e
  allTests w && payCheck w z u && Fast.active P w z u

end ElevenGeom.Phase.Pack.Transform

open Finset
namespace ElevenGeom.Phase.Pack.Grow
open Compact

def blend (x y m : ℕ) := y ^^^ ((x ^^^ y) &&& m)

lemma blend_zero {x y m i : ℕ} (h : slot m i = 0) :
    slot (blend x y m) i = slot y i := by
  rw [blend,slot_xor,slot_and,h,Nat.and_zero,Nat.xor_zero]

lemma blend_full {x y m i : ℕ} (h : slot m i = 4294967295) :
    slot (blend x y m) i = slot x i := by
  rw [blend,slot_xor,slot_and,h,and_full (slot_bound _ _),slot_xor]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor,Nat.testBit_xor]
  cases (slot y i).testBit j <;> cases (slot x i).testBit j <;> decide

def spacers (a d r : ℕ) := repeatBlock (edge a) (32*d) r

lemma spacer_outer {a d k : ℕ} (ha : a ≤ d) (r : ℕ) (hk : d*2^r ≤ k) :
    slot (spacers a d r) k = 0 := by
  induction r generalizing k with
  | zero =>
      change slot (edge a) k = 0
      rw [slot_edge,if_neg (by simpa using not_lt.mpr (ha.trans (by simpa using hk : d ≤ k)))]
  | succ n ih =>
      rw [pow_succ,← mul_assoc] at hk
      have h := show d * 2^n ≤ k by omega
      rw [spacers,repeatBlock,Nat.shiftLeft_eq (32*d) n, mul_assoc 32 d (2^n),slot_or,slot_left,
        if_neg (by omega)]
      change slot (spacers a d n) k ||| slot (spacers a d n) (k - d*2^n) = 0
      rw [ih h,ih (by omega),Nat.or_zero]

lemma spacer_read {a d : ℕ} (ha : a ≤ d) (r : ℕ) {i j : ℕ}
    (hi : i < 2^r) (hj : j < d) :
    slot (spacers a d r) (d*i+j) = if j < a then 4294967295 else 0 := by
  induction r generalizing i with
  | zero =>
      have : i = 0 := by simpa using hi
      simp [this,spacers,repeatBlock,slot_edge]
  | succ n ih =>
      rw [spacers,repeatBlock,Nat.shiftLeft_eq (32*d) n,mul_assoc 32 d (2^n),slot_or,slot_left]
      by_cases h : i < 2^n
      · have ht : d*i+j<d*2^n := by
          have he := Nat.mul_le_mul_left d h
          rw [Nat.mul_succ] at he
          omega
        rw [if_pos ht,Nat.or_zero]
        exact ih h
      have ht := Nat.mul_le_mul_left d (le_of_not_gt h)
      have hg : d*2^n ≤ d*i+j := by omega
      rw [if_neg (by omega),show d*i+j-d*2^n=d*(i-2^n)+j by rw [Nat.mul_sub];omega]
      change slot (spacers a d n) (d*i+j) ||| slot (spacers a d n) (d*(i-2^n)+j) = _
      rw [spacer_outer ha n hg,Nat.zero_or]
      apply ih
      rw [pow_succ] at hi
      omega

lemma blend_read {a d x y : ℕ} (ha : a ≤ d) (r : ℕ) {i j : ℕ}
    (hi : i < 2^r) (hj : j < d) :
    slot (blend x y (spacers a d r)) (d*i+j) =
      if j < a then slot x (d*i+j) else slot y (d*i+j) := by
  have h := spacer_read ha r hi hj
  split
  · rename_i hj'
    rw [if_pos hj'] at h
    exact blend_full h
  rename_i hj'
  rw [if_neg hj'] at h
  exact blend_zero h

def expand (w r x : ℕ) : ℕ → ℕ
  | 0 => x
  | n+1 =>
    let y := expand w r x n
    let d := w * 2^(r-1-n)
    blend y (y <<< (32*d)) (spacers (3*d) (6*d) n)

lemma expand_read (w r x n : ℕ) (hn : n ≤ r) (i : ℕ) (hi : i < 2^n)
    (j : ℕ) (hj : j < 2*(w*2^(r-n))) :
    slot (expand w r x n) (3*(w*2^(r-n))*i+j) = slot x (2*(w*2^(r-n))*i+j) := by
  induction n generalizing i j with
  | zero =>
    have : i=0 := by simpa using hi
    simp [this,expand]
  | succ n ih =>
    let d := w*2^(r-(n+1))
    have hd : w*2^(r-n)=d*2 := by
      rw [show r-n=r-(n+1)+1 by omega,pow_succ,← mul_assoc]
    have hk : i/2 < 2^n := by rw [pow_succ] at hi; omega
    have hg : j < 2*d := hj
    change slot (expand w r x (n+1)) (3*d*i+j) = slot x (2*d*i+j)
    rw [expand,show r-1-n=r-(n+1) by omega]
    rcases (show i=2*(i/2) ∨ i=2*(i/2)+1 by omega) with he|he
    · have u := ih (by omega) (i/2) hk j (by rw [hd];omega)
      rw [hd] at u
      rw [show 3*d*i+j=6*d*(i/2)+j by rw [show 6*d=3*d*2 by ring, mul_assoc (3*d)]; exact congrArg (fun t=>3*d*t+j) he]
      rw [blend_read (by omega) n hk (show j < 6*d by omega),if_pos (by omega)]
      rw [show 6*d = 3*(d*2) by ring,show 2*d*i+j=2*(d*2)*(i/2)+j by
        conv => lhs;rw [he]
        ring]
      exact u
    have u := ih (by omega) (i/2) hk (2*d+j) (by rw [hd];omega)
    rw [hd] at u
    have h₁ : 3*d*i+j=6*d*(i/2)+(3*d+j) := by
      conv => lhs;rw [he]
      ring
    have h₂ : 2*d*i+j=2*(d*2)*(i/2)+(2*d+j) := by
      conv => lhs;rw [he]
      ring
    rw [h₁,blend_read (by omega) n hk (show 3*d+j < 6*d by omega),if_neg (by omega),
      slot_left,if_neg (by omega),h₂]
    rw [show 6*d*(i/2)+(3*d+j)-d=3*(d*2)*(i/2)+(2*d+j) by
      rw [show 3*(d*2)=6*d by ring];omega]
    exact u

lemma expand_end (w r x : ℕ) {i j : ℕ} (hi : i < 2^r) (hj : j < 2*w) :
    slot (expand w r x r) (3*w*i+j) = slot x (2*w*i+j) := by
  simpa only [Nat.sub_self,pow_zero,mul_one] using
    expand_read w r x r le_rfl i hi j (by simpa using hj)

end ElevenGeom.Phase.Pack.Grow

namespace ElevenGeom.Phase.Pack.Grow

def Fits (x n b : ℕ) := ∀ i < n, slot x i ≤ b

lemma Fits.add {x y n a b : ℕ} (hx : Fits x n a) (hy : Fits y n b)
    (hb : a+b < 4294967296) (i : ℕ) (hi : i < n) :
    slot (x+y) i = slot x i + slot y i :=
  slot_add fun j hj => lt_of_le_of_lt
    (Nat.add_le_add (hx j (hj.trans_lt hi)) (hy j (hj.trans_lt hi))) hb

lemma Fits.plus {x y n a b : ℕ} (hx : Fits x n a) (hy : Fits y n b)
    (hb : a+b < 4294967296) : Fits (x+y) n (a+b) := by
  intro i hi
  rw [hx.add hy hb i hi]
  exact Nat.add_le_add (hx i hi) (hy i hi)

def fillN (n b : ℕ) := b * ones n

lemma fill_at {i n b : ℕ} (hi : i < n) (hb : b < 4294967296) : slot (fillN n b) i = b := by
  rw [fillN,slot_mul,slot_one hi,mul_one]
  intro j hj
  rw [slot_one (hj.trans_lt hi),mul_one]
  exact hb

lemma fits_fill (n : ℕ) {b : ℕ} (hb : b < 4294967296) : Fits (fillN n b) n b :=
  fun _ hi => (fill_at hi hb).le

lemma div_position {k d n : ℕ} (h : k < d*n) :
    ∃ i j, i<n ∧ j<d ∧ k=d*i+j := by
  have hd : 0<d := Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt h)
  exact ⟨k/d,k % d,(Nat.div_lt_iff_lt_mul hd).mpr (by rwa [mul_comm]),Nat.mod_lt _ hd,
    (Nat.div_add_mod k d).symm⟩

def bands (w r x t : ℕ) :=
  (expand w r x r >>> (32*(w*t))) &&& spacers w (3*w) r

lemma band_read {w r x t i j : ℕ} (ht : t<2) (hi : i<2^r) (hj : j<3*w) :
    slot (bands w r x t) (3*w*i+j) =
      if j < w then slot x (2*w*i+(w*t+j)) else 0 := by
  rw [bands,slot_and,spacer_read (by omega) r hi hj]
  split
  · rename_i he
    rw [and_full (slot_bound _ _),slot_right,
      show 3*w*i+j+w*t = 3*w*i+(w*t+j) by omega]
    have : w*t+j < 2*w := by
      rcases (show t=0 ∨ t=1 by omega) with rfl|rfl <;> simp <;> omega
    exact expand_end w r x hi this
  exact Nat.and_zero _

lemma fits_bands {w r x t b : ℕ} (ht : t<2) (hx : Fits x (2*w*2^r) b) :
    Fits (bands w r x t) (3*w*2^r) b := by
  intro k hk
  obtain ⟨i,j,hi,hj,rfl⟩ := div_position hk
  rw [band_read ht hi hj]
  split
  · rename_i he
    apply hx
    have hm := Nat.mul_le_mul_left (2*w) hi
    rw [Nat.mul_succ] at hm
    rcases (show t=0 ∨ t=1 by omega) with rfl|rfl <;> simp <;> omega
  exact Nat.zero_le _

def zeroBand (n b a c : ℕ) :=
  fillN n (4*b) + (1 <<< (32*n)) - ((a+c) &&& edge n)

lemma zero_read {n b a c i : ℕ} (ha : Fits a n (2*b)) (hc : Fits c n (2*b))
    (hb : 4*b < 4294967296) (hi : i<n) :
    slot (zeroBand n b a c) i = 4*b - (slot a i + slot c i) := by
  have top (k : ℕ) (hk : k<n) :
      slot (fillN n (4*b) + (1 <<< (32*n))) k = 4*b := by
    rw [slot_add,slot_left,if_pos hk,fill_at hk hb,add_zero]
    intro j hj
    rw [slot_left,if_pos (by omega),add_zero]
    exact slot_bound _ _
  have cut (k : ℕ) (hk : k<n) : slot ((a+c) &&& edge n) k = slot a k + slot c k := by
    rw [slot_and,slot_edge,if_pos hk,and_full (slot_bound _ _),ha.add hc (by omega) _ hk]
  have hle : (a+c) &&& edge n ≤ fillN n (4*b) + (1 <<< (32*n)) := by
    refine le_trans Nat.and_le_right ?_
    exact le_trans (Nat.sub_le _ 1) (Nat.le_add_left _ _)
  rw [zeroBand,slot_sub hle,top _ hi,cut _ hi]
  intro j hj
  rw [cut _ (hj.trans_lt hi),top _ (hj.trans_lt hi)]
  have := ha j (by omega)
  have := hc j (by omega)
  omega

def insertBand (w r b x : ℕ) :=
  let n := 3*w*2^r
  let a := bands w r x 0
  let c := bands w r x 1
  let z := zeroBand n b a c
  let s := (a + fillN n b) <<< (32*w)
  let t := (c + fillN n b) <<< (32*(2*w))
  blend z (blend s t (spacers (2*w) (3*w) r)) (spacers w (3*w) r)

def mix (b s t d : ℕ) := if d = 0 then 4*b-(s+t) else if d = 1 then s+b else t+b

lemma mix_bound {b s t : ℕ} (hs : s ≤ 2*b) (ht : t ≤ 2*b) (d : ℕ) :
    mix b s t d ≤ 4*b := by unfold mix;split_ifs <;> omega

lemma insert_read {w r b x i j : ℕ} (hx : Fits x (2*w*2^r) (2*b))
    (hb : 4*b<4294967296) (hi : i<2^r) (hj : j<w) {d : ℕ} (hd : d<3) :
    slot (insertBand w r b x) (3*w*i+(w*d+j)) =
      mix b (slot x (2*w*i+j)) (slot x (2*w*i+(w+j))) d := by
  have ha := fits_bands (by decide : 0<2) hx
  have hc := fits_bands (by decide : 1<2) hx
  have hu : 3*w*i+j < 3*w*2^r := by
    have hm := Nat.mul_le_mul_left (3*w) hi
    rw [Nat.mul_succ] at hm
    omega
  have h₀ := band_read (x:=x) (show 0<2 by decide) hi (show j<3*w by omega)
  have h₁ := band_read (x:=x) (show 1<2 by decide) hi (show j<3*w by omega)
  rw [if_pos hj,mul_zero,zero_add] at h₀
  rw [if_pos hj,mul_one] at h₁
  have hh : w*d+j < 3*w := by
    have := Nat.mul_le_mul_left w (show d≤2 by omega)
    omega
  have he := fits_fill (3*w*2^r) (show b<4294967296 by omega)
  simp only [insertBand,mix]
  rw [blend_read (by omega) r hi hh]
  rcases (show d=0 ∨ d=1 ∨ d=2 by omega) with rfl|rfl|rfl
  · rw [mul_zero,zero_add,if_pos hj,if_pos rfl,zero_read ha hc hb hu,h₀,h₁]
  · rw [if_neg (by omega),blend_read (by omega) r hi hh,if_pos (by omega),
      if_neg (by decide : ¬1=0),if_pos rfl,slot_left,if_neg (by omega),
      show 3*w*i+(w*1+j)-w = 3*w*i+j by omega,ha.add he (by omega) _ hu,
      fill_at hu (by omega),h₀]
  rw [if_neg (by omega),blend_read (by omega) r hi hh,if_neg (by omega),
    if_neg (by decide : ¬2=0),if_neg (by decide : ¬2=1),slot_left,if_neg (by omega),
    show 3*w*i+(w*2+j)-2*w = 3*w*i+j by omega,hc.add he (by omega) _ hu,
    fill_at hu (by omega),h₁]

lemma fits_insert {w r b x : ℕ} (hx : Fits x (2*w*2^r) (2*b)) (hb : 4*b<4294967296) :
    Fits (insertBand w r b x) (3*w*2^r) (4*b) := by
  intro n hn
  obtain ⟨i,k,hi,hk,rfl⟩ := div_position hn
  rw [mul_comm] at hk
  obtain ⟨d,j,hd,hj,rfl⟩ := div_position hk
  rw [insert_read hx hb hi hj hd]
  have hm := Nat.mul_le_mul_left (2*w) hi
  rw [Nat.mul_succ] at hm
  exact mix_bound (hx _ (by omega)) (hx _ (by omega)) _

end ElevenGeom.Phase.Pack.Grow

namespace ElevenGeom.Phase.Pack.Grow

def reverseDigits (x : ℕ) : ℕ → ℕ
  | 0 => x
  | n+1 =>
    let y := reverseDigits x n
    let t := 32 * 2^n
    blend (y >>> t) (y <<< t) (spacers (2^n) (2^(n+1)) (8-n))

lemma reverse_read (x n : ℕ) (hn : n≤9) (i j : ℕ) (hi : i < 2^(9-n)) (hj : j < 2^n) :
    slot (reverseDigits x n) (2^n*i+j) = slot x (2^n*i+(2^n-1-j)) := by
  induction n generalizing i j with
  | zero =>
      have : j=0 := by simpa using hj
      simp [this,reverseDigits]
  | succ n ih =>
      have hn' : 9-n=8-n+1 := by omega
      rw [show 9-(n+1)=8-n by omega] at hi
      have hit : 2*i+1<2^(9-n) := by rw [hn',pow_succ];omega
      simp only [reverseDigits]
      rw [blend_read (show 2^n ≤ (2:ℕ)^(n+1) by rw [pow_succ];omega) (8-n) hi hj]
      rw [pow_succ] at hj ⊢
      split
      · rename_i he
        rw [slot_right,
          show 2^n*2*i+j+2^n = 2^n*(2*i+1)+j by ring,ih (by omega) _ _ hit he]
        congr 1
        rw [mul_add,mul_one,← mul_assoc]
        omega
      rename_i he
      rw [slot_left,if_neg (by omega),
        show 2^n*2*i+j-2^n = 2^n*(2*i)+(j-2^n) by rw [← mul_assoc];omega,
        ih (by omega) _ _ (by omega) (by omega),← mul_assoc]
      congr 1
      omega

def input (x : ℕ) :=
  (x - fillN 512 33292288) &&& fillN 512 524287

def seedCheck (x : ℕ) :=
  (input x + (reverseDigits (input x) 9 &&& edge 512)) == fillN 512 524288

lemma fits_input (x : ℕ) : Fits (input x) 512 524288 := by
  intro i hi
  rw [input,slot_and]
  refine le_trans Nat.and_le_right ?_
  rw [fill_at hi (by decide)]
  decide

lemma seed_sum {x : ℕ} (h : seedCheck x = true) (j : ℕ) (hj : j < 512) :
    slot (input x) j + slot (input x) (511-j) = 524288 := by
  have he (i : ℕ) (hi : i<512) :
      slot (reverseDigits (input x) 9 &&& edge 512) i = slot (input x) (511-i) := by
    rw [slot_and,slot_edge,if_pos hi,and_full (slot_bound _ _)]
    simpa using reverse_read (input x) 9 le_rfl 0 i (by decide) hi
  have hr : Fits (reverseDigits (input x) 9 &&& edge 512) 512 524288 := by
    intro i hi
    rw [he i hi]
    exact fits_input x _ (by omega)
  have hg := congrArg (fun w => slot w j) (beq_iff_eq.mp h)
  rw [(fits_input x).add hr (by decide) _ hj,he j hj,fill_at hj (by decide)] at hg
  exact hg

def radius (n : ℕ) := 262144 * 2^n

def build (x : ℕ) : ℕ → ℕ
  | 0 => input x
  | n+1 => insertBand (3^n) (8-n) (radius n) (build x n)

def length (n : ℕ) := 3^n * 2^(9-n)

lemma len_step {n : ℕ} (hn : n<9) : length n = 2*3^n*2^(8-n) := by
  rw [length,show 9-n=8-n+1 by omega,pow_succ]; ring

lemma len_next (n : ℕ) : length (n+1) = 3*3^n*2^(8-n) := by
  rw [length,show 9-(n+1)=8-n by omega,pow_succ']

lemma radius_step (n : ℕ) : radius (n+1) = 2*radius n := by
  rw [radius,radius,pow_succ];ring

lemma radius_bound {n : ℕ} (hn : n<9) : 4*radius n < 4294967296 := by
  have := Nat.pow_le_pow_right (n:=2) (by decide) (show n≤8 by omega)
  unfold radius
  norm_num at this
  omega

lemma build_fits (x n : ℕ) (hn : n≤9) : Fits (build x n) (length n) (2*radius n) := by
  induction n with
  | zero => exact fits_input x
  | succ n ih =>
      have he := ih (by omega)
      rw [len_step (by omega)] at he
      rw [build,len_next,radius_step,show 2*(2*radius n)=4*radius n by ring]
      exact fits_insert he (radius_bound hn)

def tailCode (q : Q) : ℕ → ℕ
  | 0 => 0
  | t+1 => 2*tailCode q t + if atD q (8-t) = 2 then 1 else 0

def rank (q : Q) (n : ℕ) := 3^n * tailCode q (9-n) + loc q n

lemma tail_lt (q : Q) (t : ℕ) : tailCode q t < 2^t := by
  induction t with
  | zero => exact Nat.zero_lt_one
  | succ t ih =>
      rw [tailCode,pow_succ]
      split <;> omega

lemma rank_lt (q : Q) (n : ℕ) : rank q n < length n := by
  have hm := Nat.mul_le_mul_left (3^n) (tail_lt q (9-n))
  rw [Nat.mul_succ] at hm
  have := loc_lt q n
  unfold length rank
  omega

def Regular (q : Q) (n : ℕ) := ∀ i : N, n ≤ i.val → q i ≠ 0

lemma tail_opp (q : Q) (t : ℕ) (ht : t ≤ 9) (h : Regular q (9-t)) :
    tailCode q t + tailCode (-q) t = 2^t-1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
      have he := ih (by omega) (fun j hj => h j (by omega))
      let i : N := ⟨8-t,by omega⟩
      have hc : atD q (8-t) ≠ 0 := (atD_fin q i).trans_ne (h i (by dsimp [i];omega))
      have hn : atD (-q) (8-t) = -(atD q (8-t)) := by
        change atD (-q) i.val = -(atD q i.val)
        rw [atD_fin,atD_fin];rfl
      rw [tailCode,tailCode,hn,pow_succ]
      have hp : ∀ a : K, a ≠ 0 →
          (if a = 2 then 1 else 0 : ℕ) + (if -a = 2 then 1 else 0) = 1 := by decide
      have := hp _ hc
      have := Nat.two_pow_pos t
      omega

lemma loc_update (q : Q) (i : N) (c : K) {n : ℕ} (hn : n ≤ i.val) :
    loc (Function.update q i c) n = loc q n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      let j : N := ⟨n,by omega⟩
      have hj : j ≠ i := fun e => by have he := congrArg Fin.val e;dsimp [j] at he;omega
      have hu : atD (Function.update q i c) n = atD q n := by
        change atD (Function.update q i c) j.val = atD q j.val
        rw [atD_fin,atD_fin,Function.update_of_ne hj]
      rw [loc,loc,ih (by omega),hu]

lemma tail_update (q : Q) (i : N) (c : K) {t : ℕ} (ht : i.val < 9-t) :
    tailCode (Function.update q i c) t = tailCode q t := by
  induction t with
  | zero => rfl
  | succ t ih =>
      let j : N := ⟨8-t,by omega⟩
      have hj : j ≠ i := fun e => by have he := congrArg Fin.val e;dsimp [j] at he;omega
      have hu : atD (Function.update q i c) (8-t) = atD q (8-t) := by
        change atD (Function.update q i c) j.val = atD q j.val
        rw [atD_fin,atD_fin,Function.update_of_ne hj]
      rw [tailCode,tailCode,ih (by omega),hu]

lemma rank_update (q : Q) (i : N) (c : K) :
    rank (Function.update q i c) i.val =
      2*3^i.val * tailCode q (8-i.val) +
        (3^i.val * (if c = 2 then 1 else 0) + loc q i.val) := by
  rw [rank,loc_update q i c le_rfl,show 9-i.val=8-i.val+1 by omega,tailCode,tail_update _ _ _
    (by omega),show 8-(8-i.val)=i.val by omega,atD_fin,Function.update_self]
  ring

lemma rank_next (q : Q) (i : N) :
    rank q (i.val+1) =
      3*3^i.val * tailCode q (8-i.val) + (3^i.val*(q i).val + loc q i.val) := by
  rw [rank,show 9-(i.val+1)=8-i.val by omega,loc,atD_fin,pow_succ]
  ring

def score (x n : ℕ) (q : Q) : ℤ :=
  (slot (build x n) (rank q n) : ℤ) - radius n

lemma score_step (x : ℕ) (i : N) (q : Q) :
    score x (i.val+1) q =
      if q i = 0 then -(score x i.val (Function.update q i 1) +
        score x i.val (Function.update q i 2))
      else if q i = 1 then score x i.val (Function.update q i 1)
      else score x i.val (Function.update q i 2) := by
  have h := build_fits x i.val (by omega)
  rw [len_step i.isLt] at h
  have hr (t : K) : slot (build x i.val) (rank (Function.update q i t) i.val) ≤
      2*radius i.val := build_fits x _ (by omega) _ (rank_lt _ _)
  have hu := hr 1
  have hv := hr 2
  simp only [score,rank_update,ite_false,ite_true,show (1:K) ≠ 2 by decide,
    mul_one,mul_zero,zero_add] at hu hv ⊢
  rw [build,rank_next,insert_read h (radius_bound i.isLt)
    (tail_lt _ _) (loc_lt _ _) (ZMod.val_lt _),radius_step]
  unfold mix
  rcases (show ∀ t : K, t = 0 ∨ t = 1 ∨ t = 2 by decide) (q i) with he|he|he <;>
    simp only [he,show (0:K).val=0 by decide,show (1:K).val=1 by decide,
      show (2:K).val=2 by decide,show (2:K) ≠ 0 by decide,show (2:K) ≠ 1 by decide,
      show (1:K) ≠ 0 by decide,ite_true,ite_false,ite_eq_right (show (2:ℕ) ≠ 1 by decide),
      ite_eq_right (show (1:ℕ) ≠ 0 by decide),ite_eq_right (show (2:ℕ) ≠ 0 by decide),
      ite_eq_right (show (2:K) ≠ 1 by decide),ite_eq_right (show (2:K) ≠ 0 by decide),
      ite_eq_right (show (1:K) ≠ 0 by decide)] <;> omega

end ElevenGeom.Phase.Pack.Grow

open Finset
namespace ElevenGeom.Phase.Pack.Grow

def chooseSide (c : K) (s t : ℤ) := if c = 0 then -(s+t) else if c = 1 then s else t

lemma score_formula (x : ℕ) (j : N) (q : Q) :
    score x (j.val+1) q =
      chooseSide (q j) (score x j.val (Function.update q j 1))
        (score x j.val (Function.update q j 2)) := score_step x j q

lemma choose_neg (c : K) (s t : ℤ) : chooseSide (-c) (-t) (-s) = -chooseSide c s t := by
  rcases (show ∀ c : K, c = 0 ∨ c = 1 ∨ c = 2 by decide) c with rfl|rfl|rfl
  · change -(-t + -s) = -(-(s+t))
    ring
  · rfl
  rfl

lemma score_balance (x n : ℕ) (hn : n ≤ 9) (q : Q) (i : N) (hi : i.val < n) :
    ∑ c, score x n (Function.update q i c) = 0 := by
  induction n generalizing q with
  | zero => omega
  | succ n ih =>
      let j : N := ⟨n,hn⟩
      change ∑ c, score x (j.val+1) (Function.update q i c) = 0
      by_cases hij : i = j
      · subst i
        rw [Anchor.sum3]
        simp only [score_formula,Function.update_self,Function.update_idem]
        change -(score x n (Function.update q j 1) + score x n (Function.update q j 2)) +
          score x n (Function.update q j 1) + score x n (Function.update q j 2) = 0
        ring
      have hlt : i.val < n := by
        have he : i.val ≠ n := fun h => hij (Fin.ext h)
        omega
      have hu := ih (by omega) (Function.update q j 1) hlt
      have hv := ih (by omega) (Function.update q j 2) hlt
      simp only [score_formula,Function.update_of_ne (Ne.symm hij),Function.update_comm hij]
      by_cases ha : q j = 0
      · simp only [chooseSide,ha,ite_true,sum_neg_distrib,sum_add_distrib]
        change -(∑ c, score x n (Function.update (Function.update q j 1) i c) +
          ∑ c, score x n (Function.update (Function.update q j 2) i c)) = 0
        rw [hu,hv,add_zero,neg_zero]
      by_cases hb : q j = 1
      · simp only [chooseSide,if_neg ha,if_pos hb]
        exact hu
      simp only [chooseSide,if_neg ha,if_neg hb]
      exact hv

lemma score_opp {x : ℕ} (h : seedCheck x = true) (n : ℕ) (hn : n ≤ 9)
    (q : Q) (hq : Regular q n) : score x n (-q) = -score x n q := by
  induction n generalizing q with
  | zero =>
      have ht : tailCode q 9 + tailCode (-q) 9 = 511 := tail_opp q 9 le_rfl hq
      have he := seed_sum h (tailCode q 9) (tail_lt q 9)
      rw [show 511-tailCode q 9=tailCode (-q) 9 by omega] at he
      simp only [score,rank,loc,build,Nat.sub_zero,pow_zero,one_mul,add_zero,radius,mul_one]
      omega
  | succ n ih =>
      let j : N := ⟨n,hn⟩
      have reg (c : K) (hc : c ≠ 0) : Regular (Function.update q j c) n := by
        intro i hi
        by_cases he : i = j
        · subst i
          simpa using hc
        rw [Function.update_of_ne he]
        have hu : i.val ≠ n := fun h => he (Fin.ext h)
        exact hq i (by omega)
      have oe (c : K) : Function.update (-q) j (-c) = -(Function.update q j c) := by
        funext i
        by_cases he : i = j
        · simp [he]
        simp [he]
      have e₁ : Function.update (-q) j 1 = -(Function.update q j 2) := by
        simpa only [show -(2:K) = 1 by decide] using oe 2
      have e₂ : Function.update (-q) j 2 = -(Function.update q j 1) := by
        simpa only [show -(1:K) = 2 by decide] using oe 1
      have ha := ih (by omega) _ (reg 1 (by decide))
      have hb := ih (by omega) _ (reg 2 (by decide))
      change score x (j.val+1) (-q) = -score x (j.val+1) q
      rw [score_formula x j,score_formula x j,e₁,e₂,Pi.neg_apply]
      change chooseSide (-(q j)) (score x n _) (score x n _) =
        -chooseSide (q j) (score x n _) (score x n _)
      rw [ha,hb,choose_neg]

def full (x : ℕ) := build x 9 &&& floorMask
def render (x : ℕ) := full x - flat 100663296

def fitsCheck (x : ℕ) :=
  seedCheck x && ((trim (render x) + flat 100663296) == full x)

lemma render_valid {x : ℕ} (h : fitsCheck x = true) : Test (weight (render x)) := by
  simp only [fitsCheck,Bool.and_eq_true,beq_iff_eq] at h
  have hw : weight (render x) = score x 9 := by
    funext q
    have ht := congrArg (fun y => slot y (pos q)) h.2
    rw [full,slot_cut _ (pos_lt q),slot_add,slot_flat (pos_lt q) (by decide)] at ht
    · have hp : rank q 9 = pos q := by simp [rank,tailCode,pos]
      rw [score,hp,weight,show radius 9 = 134217728 by decide]
      omega
    intro i hi
    rw [slot_flat (hi.trans_lt (pos_lt q)) (by decide)]
    have := trim_bound (render x) (hi.trans_lt (pos_lt q))
    omega
  rw [hw]
  exact ⟨fun q i => score_balance x 9 le_rfl q i i.isLt,
    fun q => score_opp h.1 9 le_rfl q (fun i hi => by omega)⟩

end ElevenGeom.Phase.Pack.Grow

open Finset
namespace ElevenGeom.Phase.Pack.Grow

def complement (x : ℕ) := flat 67108864 - trim x

lemma complement_read (x : ℕ) {i : ℕ} (hi : i < len) :
    slot (complement x) i = 67108864 - slot (trim x) i := by
  have hh : trim x ≤ flat 67108864 :=
    le_trans Nat.and_le_right (Nat.mul_le_mul_right _ (by decide : 67108863 ≤ 67108864))
  rw [complement,slot_sub hh,slot_flat hi (by decide)]
  intro j hj
  rw [slot_flat (hj.trans_lt hi) (by decide)]
  exact le_trans (trim_bound x (hj.trans_lt hi)) (by decide)

lemma complement_small (x : ℕ) : Small (complement x) := by
  intro i hi
  rw [complement_read x hi]
  omega

def magnitude (x : ℕ) := peak (trim x) (complement x)

lemma mag_small (x : ℕ) : Small (magnitude x) :=
  (trim_small x).peak (complement_small x)

lemma mag_read (x : ℕ) (q : Q) :
    (slot (magnitude x) (pos q) : ℤ) = 33554432 + |weight x q| := by
  rw [magnitude,slot_peak (trim_small x) (complement_small x) (pos_lt q),
    complement_read x (pos_lt q),weight,abs_eq_max_neg]
  have := trim_bound x (pos_lt q)
  omega

lemma mag_bound (x : ℕ) {i : ℕ} (hi : i < len) :
    slot (magnitude x) i ≤ 67108864 := by
  rw [magnitude,slot_peak (trim_small x) (complement_small x) hi,complement_read x hi]
  have := trim_bound x hi
  omega

def tri (v : K → ℕ) :=
  peak (magnitude (v 0)) (peak (magnitude (v 1)) (magnitude (v 2)))

lemma tri_read (v : K → ℕ) (q : Q) :
    (slot (tri v) (pos q) : ℤ) = 33554432 + max3 (fun c => |weight (v c) q|) := by
  rw [tri,slot_peak (mag_small _) ((mag_small _).peak (mag_small _)) (pos_lt q),
    slot_peak (mag_small _) (mag_small _) (pos_lt q)]
  simp only [Nat.cast_max,mag_read,max3]
  omega

lemma tri_bound (v : K → ℕ) {i : ℕ} (hi : i < len) : slot (tri v) i ≤ 67108864 := by
  rw [tri,slot_peak (mag_small _) ((mag_small _).peak (mag_small _)) hi,
    slot_peak (mag_small _) (mag_small _) hi]
  exact max_le (mag_bound _ hi) (max_le (mag_bound _ hi) (mag_bound _ hi))

def loadV (w : Rows) := total (fun j => tri (w j))

lemma loadV_small (w : Rows) : Small (loadV w) := by
  intro i hi
  exact lt_of_le_of_lt (total_bounded hi
    (fun j _ hj => tri_bound (w j) hj) (by decide)) (by decide)

lemma loadV_read (w : Rows) (q : Q) :
    (slot (loadV w) (pos q) : ℤ) = 301989888 + load (tests w) q := by
  rw [loadV,slot_bounded (pos_lt q) (fun j _ hj => tri_bound (w j) hj) (by decide),
    Nat.cast_sum]
  simp only [tri_read,sum_add_distrib,sum_const,card_univ,N,Fintype.card_fin,
    nsmul_eq_mul,load,tests]
  norm_num

def pricePair (z : ℕ) (i j : N) :=
  if rate z i j = 0 then 0 else lien z i j

def coverV (z u : ℕ) :=
  flat (301989888+ceiling u) + total fun i => total (pricePair z i)

lemma coverV_eq (z u : ℕ) : coverV z u = cover z u := by
  have hp : pricePair z = lien z := by
    funext i j
    rw [pricePair]
    split
    · rename_i he
      rw [lien,he,zero_mul]
    rfl
  rw [coverV,hp];rfl

def payV (w : Rows) (z u : ℕ) :=
  (guard (coverV z u) (loadV w) &&& allowed) == allowed

lemma payV_sound {w : Rows} {z u : ℕ} (hp : payV w z u = true)
    (q : Q) (hq : Cap q) :
    load (tests w) q ≤ (ceiling u : ℤ) + price (rates z) q := by
  have hx := congrArg (fun x => slot x (pos q)) (beq_iff_eq.mp hp)
  rw [coverV_eq,slot_and,allowed_read hq,slot_guard (cover_small z u) (loadV_small w) (pos_lt q)] at hx
  split at hx
  · rename_i he
    rw [cover_slot _ _ (pos_lt _)] at he
    have hq := loadV_read w q
    have hv := fees_read z q
    omega
  contradiction

def inputs (l d m p bits steps e : ℕ) (j : N) (t : K) :=
  (Transform.surface l d m p bits steps e >>> (16384*(3*j.val+t.val))) &&& Braid.tape 16384

def rowsV (v : Rows) (j : N) (t : K) := render (v j t)

def good (v : Rows) :=
  all9 (fun j => fitsCheck (v j 0) && fitsCheck (v j 1) && fitsCheck (v j 2))

def trial (P : Chart) (v : Rows) (z u : ℕ) :=
  good v && payV (rowsV v) z u && Fast.active P (rowsV v) z u

def run (l k d m p bits steps e z u : ℕ) :=
  trial (Inventory.raw 9 (Inventory.fetch 9 k)) (inputs l d m p bits steps e) z u

lemma from_active {P : Chart} {w : Rows} {z u : ℕ}
    (h : Fast.active P w z u = true) :
    24 * (ceiling u : ℤ) + 4 * budgetCost P (rates z) <
      ∑ i, ∑ j, lower P (tests w) i j := by
  have hq := Fast.active_sound h
  simp only [strictCheck,decide_eq_true_eq,sumI_eq,tax_eq,lowerI_eq] at hq
  exact hq

lemma good_at {v : Rows} (ha : good v = true) (j : N) (t : K) :
    fitsCheck (v j t) = true := by
  have ht := all9_true ha j
  simp only [Bool.and_eq_true] at ht
  rcases (show ∀ c : K, c = 0 ∨ c = 1 ∨ c = 2 by decide) t with rfl|rfl|rfl
  · exact ht.1.1
  · exact ht.1.2
  exact ht.2

lemma from_good {v : Rows} (h : good v = true) (j : N) (t : K) :
    Test (tests (rowsV v) j t) := render_valid (good_at h j t)

lemma sound {P : Chart} {v : Rows} {z u : ℕ} (h : trial P v z u = true) :
    Certificate P (tests (rowsV v)) (rates z) (ceiling u) := by
  simp only [trial,Bool.and_eq_true] at h
  obtain ⟨⟨ha,hp⟩,hs⟩ := h
  exact ⟨from_good ha,fun _ _ => Int.natCast_nonneg _,by intro i;simp [rates,rate],
    Int.natCast_nonneg _,payV_sound hp,from_active hs⟩

end ElevenGeom.Phase.Pack.Grow

namespace ElevenGeom.Phase.Pack.Zip

theorem take (k d m p bits steps e z u : ℕ)
    (h : Grow.run 5 k d m p bits steps e z u = true) : Interval k (k+1) := by
  intro i hi hj
  have he : i = k := by omega
  subst i
  exact ⟨_,_,_,Grow.sound h⟩

end ElevenGeom.Phase.Pack.Zip
