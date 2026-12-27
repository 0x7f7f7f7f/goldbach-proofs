import Conjectures.GaussianBeal.CubeFiveFive.Mask
import Conjectures.GaussianBeal.CubeFiveFive.Mod9

namespace G355
open GaussianBealOdd G355M
open G355F (evalHom val val_eq val_lt cast_val div5 fifthFactor spanB readSpan)

def common (b c : G) :=
  Nat.gcd (Nat.gcd (N b) (N c))
    (Nat.gcd (b * star c).re.natAbs (b * star c).im.natAbs)

set_option maxHeartbeats 2000000 in
theorem common_le {b c : G} (h : IsCoprime b c) : common b c ≤ 1 := by
  let t := common b c
  have toInt {z : ℤ} (a : t ∣ z.natAbs) : (t:ℤ) ∣ z :=
    Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr a)
  have hd : t ∣ Nat.gcd (N b) (N c) := Nat.gcd_dvd_left _ _
  have he : t ∣ Nat.gcd (b*star c).re.natAbs (b*star c).im.natAbs := Nat.gcd_dvd_right _ _
  let d : G := ((t:ℤ):G)
  have hb : d ∣ b * star b := by
    rw [← Zsqrtd.norm_eq_mul_conj]
    exact (Zsqrtd.intCast_dvd_intCast _ _).mpr (toInt (hd.trans (Nat.gcd_dvd_left _ _)))
  have hc : d ∣ c * star c := by
    rw [← Zsqrtd.norm_eq_mul_conj]
    exact (Zsqrtd.intCast_dvd_intCast _ _).mpr (toInt (hd.trans (Nat.gcd_dvd_right _ _)))
  have hbc : d ∣ b * star c := (Zsqrtd.intCast_dvd _ _).mpr
    ⟨toInt (he.trans (Nat.gcd_dvd_left _ _)), toInt (he.trans (Nat.gcd_dvd_right _ _))⟩
  have hcb : d ∣ c * star b := by
    obtain ⟨r,hr⟩ := hbc
    refine ⟨star r, ?_⟩
    have hd' : star d = d := by simp [d]
    have hr' := congrArg star hr
    rw [star_mul,star_star,star_mul,hd',mul_comm (star r)] at hr'
    exact hr'
  obtain ⟨x,y,hxy⟩ := h
  have one : d ∣ 1 := by
    have h1 : (1:G) = x*star x*(b*star b) + x*star y*(b*star c) +
        y*star x*(c*star b) + y*star y*(c*star c) := by
      calc
        (1:G) = (x*b+y*c)*star (x*b+y*c) := by rw [hxy,star_one,one_mul]
        _ = _ := by rw [star_add,star_mul,star_mul]; ring
    rw [h1]
    exact dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right hb _) (dvd_mul_of_dvd_right hbc _))
      (dvd_mul_of_dvd_right hcb _)) (dvd_mul_of_dvd_right hc _)
  have h1 : (t:ℤ) ∣ (1:ℤ) := (Zsqrtd.intCast_dvd_intCast (d:=-1) _ _).mp
    (by rw [Int.cast_one]; exact one)
  have h2 : t ∣ 1 := Int.natCast_dvd_natCast.mp (by simpa using h1)
  exact Nat.le_of_dvd (by decide) h2

def easy (b c : G) := decide (N b < 2) || decide (N c < 2) || decide (1 < common b c)

theorem hard {a b c : G} (s : Solution a b c 3 5 5) : easy b c ≠ true := by
  intro bad
  simp only [easy,Bool.or_eq_true,decide_eq_true_eq] at bad
  have := common_le s.bc
  have := s.hb
  have := s.hc
  omega

def clean (f : ℕ → Bool) (z start : ℕ) : ℕ → Bool
  | 0 => z == 0 || f start
  | k+1 => z == 0 ||
    (clean f (z % 2^(2^k)) start k && clean f (z >>> (2^k)) (start+2^k) k)

theorem readClean {f : ℕ → Bool} {z start k i : ℕ}
    (ok : clean f z start k = true) (hi : i < 2^k) (hit : z.testBit i = true) :
    f (start+i) = true := by
  have nz : z ≠ 0 := by rintro rfl; simp at hit
  induction k generalizing z start i with
  | zero =>
    have hi' : i = 0 := by simpa using hi
    simp [clean,nz] at ok
    simpa [hi'] using ok
  | succ k ih =>
    simp only [clean,Bool.or_eq_true,beq_iff_eq,Bool.and_eq_true] at ok
    have h := ok.resolve_left nz
    rw [pow_succ] at hi
    by_cases lt : i < 2^k
    · have bit : (z % 2^(2^k)).testBit i = true := by
        rw [Nat.testBit_mod_two_pow,decide_eq_true lt,hit]; rfl
      exact ih h.1 lt bit (by intro e; rw [e] at bit; simp at bit)
    have bit : (z >>> (2^k)).testBit (i-2^k) = true := by
      rw [Nat.testBit_shiftRight,Nat.add_sub_of_le (by omega),hit]
    have t := ih h.2 (show i-2^k < 2^k by omega) bit (by intro e; rw [e] at bit; simp at bit)
    rwa [Nat.add_assoc,Nat.add_sub_of_le (by omega)] at t

structure Gate where
  p : ℕ
  e : ℕ
  inv : ℕ
  cubes : ℕ
  raw : ℕ

def test (d : G) (g : Gate) (i : ℕ) :=
  ((9*i + val g.p g.e d)^5 - (9*i)^5) % g.p

def valid (d : G) (g : Gate) : Bool :=
  (decide (0 < g.p) && decide (g.p ≤ 397) && ((g.e*g.e+1) % g.p == 0)) &&
  ((9*g.inv) % g.p == 1 % g.p) &&
  spanB (fun i => g.cubes.testBit (i^3 % g.p)) 0 g.p &&
  spanB (fun i => !g.cubes.testBit (test d g i) || g.raw.testBit i) 0 g.p

def point (base : G) (x y : ℕ) : G := base + ⟨9*x,9*y⟩

def shift (base : G) (l : ℕ) (g : Gate) :=
  (g.e*(16*l)+g.inv * val g.p g.e base) % g.p

def slice (base : G) (l : ℕ) (g : Gate) :=
  block 1381 g.p g.e g.raw 4 >>> shift base l g

set_option maxHeartbeats 2000000 in
theorem readGate {a b c d base : G} {g : Gate} {x y l : ℕ} (eq : a^3 + b^5 = c^5)
    (ed : b+d = c) (hb : b = point base x (16*l+y))
    (hx : x < 1381) (hy : y < 16) (ok : valid d g = true) :
    (slice base l g).testBit (y * stride 1381 + x) = true := by
  simp only [valid,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨hp,hp'⟩,he⟩,hi⟩,hu⟩,hv⟩ := ok
  let F := evalHom he
  let i := (x + g.e*y + shift base l g) % g.p
  have ht : shift base l g < g.p := Nat.mod_lt _ hp
  apply block_read hp hp' (by decide) hx hy ht
  have lt : i < g.p := Nat.mod_lt _ hp
  have t := readSpan hv (Nat.zero_le i) (by omega)
  have m := readSpan hu (Nat.zero_le (val g.p g.e a)) (by simpa using val_lt hp g.e a)
  have inv : (9:ZMod g.p) * (g.inv:ZMod g.p) = 1 := by
    have h := (ZMod.natCast_eq_natCast_iff' _ _ g.p).mpr hi
    simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using h
  have bi : ((9*i:ℕ) : ZMod g.p) = F b := by
    have te : F (⟨9*x,9*(16*l+y)⟩:G) =
        9*(x:ZMod g.p) + 9*(16*(l:ZMod g.p) + y) * (g.e:ZMod g.p) := by
      change (((9*(x:ℤ):ℤ) : ZMod g.p) +
        ((9*(16*(l:ℤ)+(y:ℤ)):ℤ) : ZMod g.p) * (g.e:ZMod g.p)) = _
      push_cast
      rfl
    simp only [hb,point,map_add,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,te]
    simp only [i,shift,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,ZMod.natCast_mod,cast_val hp he]
    change _ = evalHom he base + _
    linear_combination evalHom he base * inv
  have tv : test d g i = val g.p g.e a ^ 3 % g.p := by
    unfold test
    apply (ZMod.natCast_eq_natCast_iff' _ _ g.p).mp
    rw [Nat.cast_sub (Nat.pow_le_pow_left (Nat.le_add_right _ _) 5)]
    rw [Nat.cast_pow,Nat.cast_add,bi,cast_val hp he,Nat.cast_pow,bi,Nat.cast_pow,cast_val hp he]
    have eq' := congrArg F eq
    rw [← ed,map_add,map_pow,map_pow,map_pow,map_add] at eq'
    change (F b + F d)^5 - F b^5 = F a^3
    linear_combination -eq'
  rw [tv,m,Bool.not_true,Bool.false_or] at t
  exact t

def seed := (2^1381-1)*((2^(16*stride 1381)-1)/(2^(stride 1381)-1))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem full : spanB (fun y => (seed >>> (y * stride 1381)) % 2^1381 == 2^1381-1) 0 16 = true := by
  decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 2000000 in
theorem startBit {x y w n z s : ℕ} (hx : x < w) (hy : y < n)
    (hf : spanB (fun y => (z >>> (y * s)) % 2^w == 2^w-1) 0 n = true) :
    z.testBit (y * s + x) = true := by
  have hy0 : y < 0+n := by omega
  have q0 := readSpan hf (Nat.zero_le y) hy0
  have t := beq_iff_eq.mp q0
  have q := congrArg (fun z : ℕ => z.testBit x) t
  simp only [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one,
    decide_eq_true hx,Bool.true_and] at q
  exact q

def inspect (d base : G) (l i : ℕ) :=
  let b := point base (i % stride 1381) (16*l+i/stride 1381)
  easy b (b+d)

def scan (d base : G) (l acc : ℕ) : List Gate → Bool
  | [] => clean (inspect d base l) acc 0 16
  | g::gs =>
    let z := acc &&& slice base l g
    z == 0 || scan d base l z gs

set_option maxHeartbeats 2000000 in
theorem readScan {a b c d base : G} {x y l acc : ℕ} {gs : List Gate}
    (s : Solution a b c 3 5 5) (ed : b+d=c) (hb : b = point base x (16*l+y))
    (hx : x < 1381) (hy : y < 16) (bit : acc.testBit (y * stride 1381 + x) = true)
    (ok : gs.all (valid d) = true) (sc : scan d base l acc gs = true) : False := by
  induction gs generalizing acc with
  | nil =>
    have ti : y * stride 1381 + x < 2^16 := by unfold stride; omega
    have t := readClean (f:=inspect d base l) (z:=acc) (start:=0) sc ti bit
    have rm : (y * stride 1381 + x) % stride 1381 = x := by unfold stride; omega
    have dv : (y * stride 1381 + x) / stride 1381 = y := by unfold stride; omega
    simp only [inspect,zero_add,rm,dv,← hb,ed] at t
    exact hard s t
  | cons g gs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    have nextBit : (acc &&& slice base l g).testBit (y * stride 1381 + x) = true := by
      rw [Nat.testBit_and,bit,readGate s.eqn ed hb hx hy ok.1]; rfl
    rw [scan,Bool.or_eq_true] at sc
    rcases sc with h0|sc
    · simp [beq_iff_eq.mp h0] at nextBit
    exact ih nextBit ok.2 sc

def offset (x y : ℕ) : G := ⟨(x:ℤ)-6210,(y:ℤ)-6210⟩

def sweep (j : ℕ) (d : G) (gs : List Gate) :=
  spanB (fun i => spanB (fun k => !good j d i k ||
    spanB (fun l => scan d (offset i k) l seed gs) 0 87) 0 9) 0 9

def Safe (j : ℕ) (d : G) : Prop :=
  ∀ a b c z : G, Solution a b c 3 5 5 → b+d = c → fifthFactor c (-b) = div5 j * z^3 →
    N b ≤ 6210^2 → False

set_option maxHeartbeats 2000000 in
theorem complete {j : ℕ} {d : G} {gs : List Gate} (hj : j < 4)
    (ok : gs.all (valid d) = true) (h : sweep j d gs = true) : Safe j d := by
  intro a b c z s dh hfactor size
  obtain ⟨⟨xl,xu⟩,⟨yl,yu⟩⟩ := G355F.coord_bound b 6210 (by exact_mod_cast size) (by omega)
  let u := (b.re % 9).toNat
  let v := (b.im % 9).toNat
  let x := ((b.re+6210)/9).toNat
  let t := ((b.im+6210)/9).toNat
  let l := t/16
  let y := t % 16
  have h0 := readSpan h (Nat.zero_le u) (by unfold u; omega)
  have h1 := readSpan h0 (Nat.zero_le v) (by unfold v; omega)
  have hh : good j d u v = true := good_of_factor (b:=b) (d:=d) (z:=z) hj (by rwa [dh])
  rw [hh,Bool.not_true,Bool.false_or] at h1
  have h2 := readSpan h1 (Nat.zero_le l) (by unfold l t; omega)
  have hx : x < 1381 := by unfold x;omega
  have hy : y < 16 := Nat.mod_lt _ (by decide)
  have hb : b = point (offset u v) x (16*l+y) := by
    apply Zsqrtd.ext <;> simp only [point,offset,Zsqrtd.re_add,Zsqrtd.im_add,u,v,x,l,y,t] <;>
      push_cast <;> omega
  exact readScan s dh hb hx hy (startBit hx hy full) ok h2
end G355
