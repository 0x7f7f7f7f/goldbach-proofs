import Conjectures.GaussianBeal.FourFiveFive.TwinBounds
namespace QuartPair
open GaussianBealOdd
open Twin (val val_eq val_lt evalHom cast_val val_shift_by spanB readSpan periodic div5)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def spin (n : ℕ) : G :=
  if n=0 then 1 else if n=1 then -1 else if n=2 then ⟨0,1⟩ else ⟨0,-1⟩

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
structure Row where
  j : ℕ
  n : ℕ
  u : ℕ
  v : ℕ

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def delta (t : Row) : G := spin t.n * div5 t.j ^ 3 * (⟨t.u,t.v⟩:G)^4

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
structure Gate where
  p : ℕ
  e : ℕ
  fourth : ℕ
  raw : ℕ

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def easy (b c : G) : Bool :=
  let ds : List G := [0,1,-1,⟨0,1⟩,⟨0,-1⟩,⟨1,1⟩,⟨1,-1⟩,⟨-1,1⟩,⟨-1,-1⟩]
  ds.any (fun t => decide (c=t*b) || decide (b=t*c)) ||
  decide (b.re % 2=0 ∧ b.im % 2=0 ∧ c.re % 2=0 ∧ c.im % 2=0)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem hard {a b c : G} (s : Solution a b c 4 5 5) : easy b c ≠ true := by
  intro h
  simp only [easy,Bool.or_eq_true,List.any_eq_true,decide_eq_true_eq] at h
  rcases h with (⟨t,_,h|h⟩|⟨h1,h2,h3,h4⟩)
  · exact ((nontrivial_iff _).mp s.hb).2 (s.bc.isUnit_of_dvd' (dvd_refl b) ⟨t,h.trans (mul_comm _ _)⟩)
  · exact ((nontrivial_iff _).mp s.hc).2 (s.bc.isUnit_of_dvd' ⟨t,h.trans (mul_comm _ _)⟩ (dvd_refl c))
  · have bd := (Zsqrtd.intCast_dvd 2 b).mpr ⟨Int.dvd_of_emod_eq_zero h1,Int.dvd_of_emod_eq_zero h2⟩
    have cd := (Zsqrtd.intCast_dvd 2 c).mpr ⟨Int.dvd_of_emod_eq_zero h3,Int.dvd_of_emod_eq_zero h4⟩
    exact ((nontrivial_iff ((2:ℤ):G)).mp (by decide)).2 (s.bc.isUnit_of_dvd' bd cd)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def bits (g : Gate) : ℕ :=
  g.raw * ((2^(g.p*(2523/g.p+2))-1)/(2^g.p-1))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def lhs (t : Row) (g : Gate) (u : ℕ) :=
  ((val g.p g.e (delta t)+u)^5 + (g.p-u^5 % g.p)) % g.p

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def valid (t : Row) (g : Gate) : Bool :=
  decide (0 < g.p) && ((g.e*g.e+1) % g.p == 0) &&
  spanB (fun u => g.fourth.testBit (u^4 % g.p)) 0 g.p &&
  spanB (fun u => !(g.fourth.testBit (lhs t g u)) || (bits g).testBit u) 0 g.p &&
  (((bits g) >>> g.p) % 2^2523 == bits g % 2^2523)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def shift (g : Gate) (y : ℕ) :=
  (g.e*y+(g.p - ((1+g.e)*1261) % g.p)) % g.p
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def point (x y : ℕ) : G := ⟨(x:ℤ)-1261,(y:ℤ)-1261⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def scan (t : Row) (y acc : ℕ) : List Gate → Bool
  | [] => spanB (fun x => !(acc.testBit x) ||
      easy (point x y) (delta t+point x y)) 0 2523
  | g::gs =>
    let z := acc &&& (bits g >>> shift g y)
    z == 0 || scan t y z gs

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def testRow (t : Row) (gs : List Gate) : Bool :=
  gs.all (valid t) && spanB (fun y => scan t y (2^2523-1) gs) 0 2523

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def Complete (t : Row) : Prop :=
  ∀ a b c : G, Solution a b c 4 5 5 → c-b = delta t → N b ≤ 1261 ^ 2 → False

variable {a b c : G} {t : Row} {g : Gate} {x y : ℕ}

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem lhs_eq (s : Solution a b c 4 5 5) (h : c-b=delta t)
    (hp : 0 < g.p) (he : (g.e*g.e+1) % g.p=0) :
    lhs t g (val g.p g.e b) = val g.p g.e a ^ 4 % g.p := by
  unfold lhs
  apply (ZMod.natCast_eq_natCast_iff' _ _ g.p).mp
  rw [Nat.cast_add,Nat.cast_sub (Nat.mod_lt _ hp).le,ZMod.natCast_self,ZMod.natCast_mod,
    Nat.cast_pow,Nat.cast_add,Nat.cast_pow,Nat.cast_pow,cast_val hp he,cast_val hp he,cast_val hp he,←h,map_sub]
  have e := congrArg (evalHom he) s.eqn
  simp only [map_add,map_pow] at e
  linear_combination -e

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem readGate (s : Solution a b c 4 5 5) (h : c-b=delta t)
    (hx : x < 2523) (hb : b=point x y) (ok : valid t g = true) :
    (bits g >>> shift g y).testBit x = true := by
  simp only [valid,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨hp,he⟩,hu⟩,hv⟩,hm⟩ := ok
  have img := readSpan hu (Nat.zero_le (val g.p g.e a)) (by simpa using val_lt hp g.e a)
  have bit := readSpan hv (Nat.zero_le (val g.p g.e b)) (by simpa using val_lt hp g.e b)
  simp only [lhs_eq s h hp he,img,Bool.not_true,Bool.false_or] at bit
  have sh : shift g y < g.p := Nat.mod_lt _ hp
  have eq : (shift g y+x) % g.p = val g.p g.e b := by
    rw [hb,val_shift_by (k:=1261) hp (by simp [point]) (by simp [point])]
    norm_num only [point,sub_add_cancel,Int.toNat_natCast,shift,Nat.mod_add_mod,Nat.cast_ofNat]
    rw [Nat.add_comm _ x,Nat.add_assoc]
  rwa [Nat.testBit_shiftRight,periodic hp hm (by omega : shift g y+x<2523+g.p),eq]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem readScan {gs : List Gate} {acc : ℕ}
    (s : Solution a b c 4 5 5) (h : c-b=delta t)
    (hx : x < 2523) (hb : b=point x y) (hit : acc.testBit x = true)
    (ok : gs.all (valid t) = true) (sc : scan t y acc gs = true) : False := by
  induction gs generalizing acc with
  | nil =>
    rw [scan] at sc
    have h0 := readSpan sc (Nat.zero_le x) (by omega)
    exact hard s (by simpa only [hit,Bool.not_true,Bool.false_or,←hb,←h,sub_add_cancel] using h0)
  | cons g gs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    have nb : (acc &&& (bits g >>> shift g y)).testBit x = true := by
      rw [Nat.testBit_and,hit,readGate s h hx hb ok.1];rfl
    rw [scan,Bool.or_eq_true] at sc
    rcases sc with h0|sc
    · simp [beq_iff_eq.mp h0] at nb
    · exact ih nb ok.2 sc

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem complete {gs : List Gate} (ok : testRow t gs = true) : Complete t := by
  intro a b c s h hn
  obtain ⟨⟨xl,xu⟩,⟨yl,yu⟩⟩ := Twin.coord_bound b 1261 (by exact_mod_cast hn) (by omega)
  let x := (b.re+1261).toNat
  let y := (b.im+1261).toNat
  have hx : x < 2523 := by unfold x;omega
  have hy : y < 2523 := by unfold y;omega
  have hb : b=point x y := by ext <;> simp only [point,x,y] <;> omega
  rw [testRow,Bool.and_eq_true] at ok
  have sc := readSpan ok.2 (Nat.zero_le y) (by omega)
  exact readScan s h hx hb (by rw [Nat.testBit_two_pow_sub_one];exact decide_eq_true hx) ok.1 sc

end QuartPair
