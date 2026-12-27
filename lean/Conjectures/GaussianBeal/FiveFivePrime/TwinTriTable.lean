import Conjectures.GaussianBeal.FiveFivePrime.TwinTriSet
namespace Twin.Tri
open GaussianBealOdd

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def eqn (x y z : G) : Prop :=
  (x+y-z)^5+(y+z-x)^5+(z+x-y)^5=0

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
structure Gate where
  p : ℕ
  e : ℕ
  fibres : ℕ
  matrix : List ℕ

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def extract (n i : ℕ) := (n >>> (496*i)) % 2^496
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def lookup (g : Gate) (i j : ℕ) : ℕ := extract (g.matrix.getD i 0) j
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def tag (g : Gate) (x : Mark) := val g.p g.e x.z

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def check (p x y z : ℕ) : Bool :=
  ((x+y+(p-z))^5+(y+z+(p-x))^5+(z+x+(p-y))^5) % p == 0

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def gridOK (g : Gate) (u v w : ℕ) : Bool :=
  let f := extract g.fibres w
  !(check g.p u v w) || (f &&& lookup g u v == f)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def valid (g : Gate) : Bool :=
  decide (0 < g.p) && ((g.e*g.e+1) % g.p == 0) &&
  pool.all (fun t => (extract g.fibres (tag g t)).testBit t.i) &&
  spanB (fun u => spanB (fun v => spanB (gridOK g u v) 0 g.p) 0 g.p) 0 g.p

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def clear (x y : Mark) (m : ℕ) : List Gate → Bool
  | [] => m == 0
  | g :: gs =>
    let n := m &&& lookup g (tag g x) (tag g y)
    n == 0 || clear x y n gs

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def clearLine (gs : List Gate) (x : Mark) : Bool :=
  pool.all fun y => clear x y (2^496-1) gs

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem checked {x y z : Mark} {g : Gate} (hp : 0 < g.p) (he : (g.e*g.e+1) % g.p=0)
    (h : eqn x.z y.z z.z) : check g.p (tag g x) (tag g y) (tag g z) = true := by
  have hx := (val_lt hp g.e x.z).le
  have hy := (val_lt hp g.e y.z).le
  have hz := (val_lt hp g.e z.z).le
  unfold check tag
  rw [beq_iff_eq,←Nat.dvd_iff_mod_eq_zero,←ZMod.natCast_eq_zero_iff]
  unfold eqn at h
  have e := congrArg (evalHom he) h
  simp only [map_add,map_sub,map_pow,map_zero] at e
  simp only [Nat.cast_add,Nat.cast_pow,Nat.cast_sub hx,Nat.cast_sub hy,Nat.cast_sub hz,
    ZMod.natCast_self,cast_val hp he,zero_sub,←sub_eq_add_neg]
  exact e

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem readGate {x y z : Mark} {g : Gate} (h : eqn x.z y.z z.z)
    (hz : z ∈ pool) (ok : valid g = true) :
    (lookup g (tag g x) (tag g y)).testBit z.i = true := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true] at ok
  obtain ⟨⟨⟨hp,he⟩,hf⟩,hm⟩ := ok
  have lim (t : Mark) : tag g t < 0+g.p := by rw [zero_add];exact val_lt hp _ _
  have hu := readSpan hm (Nat.zero_le _) (lim x)
  have hv := readSpan hu (Nat.zero_le _) (lim y)
  have hw := readSpan hv (Nat.zero_le _) (lim z)
  simp only [gridOK,checked hp he h,Bool.not_true,Bool.false_or,beq_iff_eq] at hw
  have q := congrArg (fun n : ℕ => n.testBit z.i) hw
  simpa only [Nat.testBit_and,hf z hz,Bool.true_and] using q

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem impossible {x y z : Mark} {gs : List Gate} {m : ℕ} (h : eqn x.z y.z z.z)
    (hz : z ∈ pool) (hit : m.testBit z.i = true)
    (ok : gs.all valid = true) (s : clear x y m gs = true) : False := by
  induction gs generalizing m with
  | nil =>
    rw [clear,beq_iff_eq] at s
    simp [s] at hit
  | cons g gs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    have b : (m &&& lookup g (tag g x) (tag g y)).testBit z.i = true := by
      rw [Nat.testBit_and,hit,readGate h hz ok.1];rfl
    rw [clear,Bool.or_eq_true] at s
    rcases s with e|s
    · simp [beq_iff_eq.mp e] at b
    · exact ih b ok.2 s

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem done {x y z : Mark} {gs : List Gate} (hx : x ∈ pool) (hy : y ∈ pool) (hz : z ∈ pool)
    (ok : gs.all valid = true) (c : pool.all (clearLine gs) = true) :
    ¬eqn x.z y.z z.z := by
  have q := List.all_eq_true.mp c x hx
  have s := List.all_eq_true.mp q y hy
  intro h
  refine impossible h hz ?_ ok s
  rw [Nat.testBit_two_pow_sub_one]
  exact List.all_eq_true.mp allSmall z hz

end Twin.Tri
