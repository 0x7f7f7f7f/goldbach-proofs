import Conjectures.GaussianBeal.QuinticSevenGap.ResiduesDefs

namespace QSG.Res
open G33

-- Real parts of the third, fifth and seventh powers, with p-1 in place of -1.
def r3 (p u v : Nat) := u^3+(p-1)*3*u*v^2
def r5 (p u v : Nat) := u^5+(p-1)*10*u^3*v^2+5*u*v^4
def r7 (p u v : Nat) := u^7+35*u^3*v^4+(p-1)*(21*u^5*v^2+7*u*v^6)

def key (p u v : Nat) := u % p + p * (v % p)
def cube (p u v : Nat) := key p (r3 p u v) ((p-1)*r3 p v u)
def delta (p x y u v : Nat) :=
  key p (r7 p x y + (p-1)*r5 p u v) ((p-1)*(r7 p y x + r5 p v u))

def tableOK (p m : Nat) (f : Nat → Nat → List (Nat × Nat)) : Bool :=
  spanB (fun u => spanB (fun v => m.testBit (cube p u v)) 0 p) 0 p &&
  spanB (fun x => spanB (fun y =>
    spanB (fun u => spanB (fun v =>
      !(m.testBit (delta p x y u v)) ||
        (f x y).contains ((u+13307) % p, (v+13307) % p)) 0 p) 0 p) 0 p) 0 p

theorem certified {p m x y u v a b : Nat} {f : Nat → Nat → List (Nat × Nat)}
    (h : tableOK p m f = true)
    (hx : x < p) (hy : y < p) (hu : u < p) (hv : v < p)
    (ha : a < p) (hb : b < p)
    (he : cube p a b = delta p x y u v) :
    ((u+13307) % p, (v+13307) % p) ∈ f x y := by
  rw [tableOK, Bool.and_eq_true] at h
  have get {g : Nat → Bool} {i : Nat} (hh : spanB g 0 p = true) (hi : i < p) :
      g i = true := readSpan hh (Nat.zero_le i) (by omega)
  have hh0 := get h.1 ha
  have hh := get hh0 hb
  have cc0 := get h.2 hx
  have cc1 := get cc0 hy
  have cc2 := get cc1 hu
  have cc := get cc2 hv
  rw [← he, hh, Bool.not_true, Bool.false_or] at cc
  exact List.contains_iff_mem.mp cc

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem cert9 : tableOK 9 5939851591734510224131 residues9 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem cert13 :
    tableOK 13 114225821624385994853594970135555627472906105123 residues13 = true := by
  decide +kernel

end QSG.Res
