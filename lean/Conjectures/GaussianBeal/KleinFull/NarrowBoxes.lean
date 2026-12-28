import Conjectures.GaussianBeal.KleinFull.Fast
import Conjectures.GaussianBeal.KleinFull.Reject
import Conjectures.GaussianBeal.KleinFull.Split
import Conjectures.GaussianBeal.KleinFull.Tiny
import Mathlib.Tactic.IntervalCases
import Conjectures.GaussianBeal.KleinFull.NarrowWindows

namespace GKlein.Cub.Rapid

def B : ℕ := 0x100000000000000000000000000000000
def D : ℕ := B/2
def P : ℕ := B*B+1
def C : ℕ := (B+1)*D

def fastN (z : G) : ℕ := Nat.add (Nat.mul z.re.natAbs z.re.natAbs) (Nat.mul z.im.natAbs z.im.natAbs)
def dist (a b : ℕ) : ℕ := Nat.add (Nat.sub a b) (Nat.sub b a)
def put (x : ℤ) : ℕ := match x with
  | .ofNat n => n
  | .negSucc n => Nat.mul (n+1) (B*B)
def key (z : G) : ℕ := Nat.add (put z.re) (Nat.mul B (put z.im))

/-- One nonnegative representative modulo B²+1, with a separate L¹ bound.
The complex coordinates are evaluated only when the bound is too large. -/
def Valid (k m : ℕ) (z : G) : Prop :=
  z.re.natAbs + z.im.natAbs ≤ m ∧
    ∃ t : ℤ, (k:ℤ) = z.re + (B:ℤ)*z.im + (P:ℤ)*t

structure E where
  k : ℕ
  m : ℕ
  z : G
  valid : Valid k m z

private lemma put_data (n : ℤ) : ∃ t : ℤ, (put n:ℤ) = n + (P:ℤ)*t := by
  cases n with
  | ofNat n => exact ⟨0,by simp [put]⟩
  | negSucc n =>
    refine ⟨(n:ℤ)+1,?_⟩
    change (((n+1)*(B*B) : ℕ):ℤ) = _
    rw [Int.negSucc_eq]
    unfold P
    push_cast
    ring

private lemma key_data (z : G) : Valid (key z) (z.re.natAbs + z.im.natAbs) z := by
  obtain ⟨a,ha⟩ := put_data z.re
  obtain ⟨b,hb⟩ := put_data z.im
  refine ⟨le_rfl,a+(B:ℤ)*b,?_⟩
  change ((put z.re+B*put z.im:ℕ):ℤ) = _
  rw [Nat.cast_add,Nat.cast_mul,ha,hb]
  ring

private lemma add_data (a b : E) : Valid (a.k+b.k) (a.m+b.m) (a.z+b.z) := by
  obtain ⟨h,α,hα⟩ := a.valid
  obtain ⟨k,β,hβ⟩ := b.valid
  refine ⟨?_,α+β,?_⟩
  · simp only [Zsqrtd.re_add,Zsqrtd.im_add]
    have u := Int.natAbs_add_le a.z.re b.z.re
    have v := Int.natAbs_add_le a.z.im b.z.im
    omega
  · rw [Nat.cast_add,hα,hβ,Zsqrtd.re_add,Zsqrtd.im_add]
    ring

private lemma sub_data (a b : E) :
    Valid (a.k+(B*B)*b.k) (a.m+b.m) (a.z-b.z) := by
  obtain ⟨h,α,hα⟩ := a.valid
  obtain ⟨k,β,hβ⟩ := b.valid
  refine ⟨?_,α-β+(b.k:ℤ),?_⟩
  · simp only [Zsqrtd.re_sub,Zsqrtd.im_sub]
    have u := Int.natAbs_sub_le a.z.re b.z.re
    have v := Int.natAbs_sub_le a.z.im b.z.im
    omega
  · rw [Nat.cast_add,Nat.cast_mul,hα,hβ,Zsqrtd.re_sub,Zsqrtd.im_sub]
    unfold P
    push_cast
    ring

private lemma mul_data (a b : E) : Valid (a.k*b.k) (a.m*b.m) (a.z*b.z) := by
  obtain ⟨h,α,hα⟩ := a.valid
  obtain ⟨k,β,hβ⟩ := b.valid
  refine ⟨?_,a.z.im*b.z.im+α*(b.k:ℤ)+(a.z.re+(B:ℤ)*a.z.im)*β,?_⟩
  · rw [Zsqrtd.re_mul,Zsqrtd.im_mul]
    refine (Nat.add_le_add (Int.natAbs_add_le _ _) (Int.natAbs_add_le _ _)).trans ?_
    simp only [Int.natAbs_mul,Int.natAbs_neg,Int.natAbs_one,one_mul]
    apply le_trans _ (Nat.mul_le_mul h k)
    exact le_of_eq (by ring)
  · rw [Nat.cast_mul,hα,hβ,Zsqrtd.re_mul,Zsqrtd.im_mul]
    unfold P
    push_cast
    ring

def e (z : G) : E := ⟨key z,Nat.add z.re.natAbs z.im.natAbs,z,key_data z⟩
def add (a b : E) : E :=
  ⟨Nat.add a.k b.k,Nat.add a.m b.m,a.z+b.z,add_data a b⟩
def sub (a b : E) : E :=
  ⟨Nat.add a.k (Nat.mul (B*B) b.k),Nat.add a.m b.m,a.z-b.z,sub_data a b⟩
def mul (a b : E) : E :=
  ⟨Nat.mul a.k b.k,Nat.mul a.m b.m,a.z*b.z,mul_data a b⟩
def sq (a : E) : E :=
  ⟨Nat.mul a.k a.k,Nat.mul a.m a.m,a.z^2,by rw [pow_two]; exact mul_data a a⟩
def cb (a : E) : E :=
  ⟨Nat.mul a.k (Nat.mul a.k a.k),Nat.mul a.m (Nat.mul a.m a.m),a.z^3,by
    rw [pow_succ',pow_two];exact mul_data a (mul a a)⟩
def dbl (a : E) : E := ⟨Nat.mul 2 a.k,Nat.mul 2 a.m,2*a.z,mul_data (e 2) a⟩
def tri (a : E) : E := ⟨Nat.mul 3 a.k,Nat.mul 3 a.m,3*a.z,mul_data (e 3) a⟩
def quad (a : E) : E := ⟨Nat.mul 4 a.k,Nat.mul 4 a.m,4*a.z,mul_data (e 4) a⟩
def unpack (u : E) : ℕ := Nat.mod (Nat.add u.k C) P
def emit (u : E) : G :=
  if u.m < D then
    let v := unpack u
    ⟨(Nat.mod v B : ℕ) - (D:ℤ),(Nat.div v B : ℕ) - (D:ℤ)⟩
  else u.z
def size (u : E) : ℕ :=
  if u.m < D then
    let v := unpack u
    let x := dist (Nat.mod v B) D
    let y := dist (Nat.div v B) D
    Nat.add (Nat.mul x x) (Nat.mul y y)
  else fastN u.z

def m (f : Form) : E := sub (sq (e f.b)) (mul (e f.a) (e f.d))
def u2 (f : Form) : E :=
  let a := e f.a
  let b := e f.b
  add (sub (dbl (cb b)) (mul (mul (tri a) b) (e f.d))) (mul (sq a) (e f.e))
def v (f : Form) (p q : E) : E :=
  add (add (add (mul (e f.a) (cb p)) (mul (mul (tri (e f.b)) (sq p)) q))
    (mul (mul (tri (e f.d)) p) (sq q))) (mul (e f.e) (cb q))
def h (f : Form) (p q : E) : E :=
  let a := e f.a
  let b := e f.b
  let d := e f.d
  let g := e f.e
  add (add (mul (m f) (sq p)) (mul (mul (sub (mul b d) (mul a g)) p) q))
    (mul (sub (sq d) (mul b g)) (sq q))
def j (f : Form) (p q : E) : E :=
  let a := e f.a
  let b := e f.b
  let d := e f.d
  let g := e f.e
  let c₁ := mul (sub (cb b) (mul (mul (dbl a) b) d)) (cb p)
  let c₂ := mul (mul (mul (tri a) (sq d)) (sq p)) q
  let c₃ := mul (mul (tri (sub (sub (mul (sq b) g) (mul (mul a d) g)) (mul b (sq d)))) p) (sq q)
  let c₄ := mul (sub (sub (mul (mul b d) g) (cb d)) (mul a (sq g))) (cb q)
  add (add (sub c₁ c₂) c₃) c₄
def u (f : Form) (p q : E) :=
  add (dbl (j f p q)) (mul (add (mul (e f.b) (e f.d)) (mul (e f.a) (e f.e))) (v f p q))

def x (L : Mat) (p q : G) : E := add (mul (e L.a) (e p)) (mul (e L.d) (e q))
def y (L : Mat) (p q : G) : E := add (mul (e L.b) (e p)) (mul (e L.e) (e q))
def det (L : Mat) : E := sub (mul (e L.a) (e L.e)) (mul (e L.b) (e L.d))
def compose (L B : Mat) : Mat :=
  ⟨emit (x L B.a B.b),emit (y L B.a B.b),emit (x L B.d B.e),emit (y L B.d B.e)⟩

def dvs (g : G) (z : E) : Bool :=
  let n := fastN g
  let p := mul z (e (star g))
  let a := unpack p
  if p.m < D ∧ 0<n then
    ((Nat.mod (dist (Nat.mod a B) D) n) == 0) && ((Nat.mod (dist (Nat.div a B) D) n) == 0)
  else divides g z.z
def coprime (z : E) (g : G) : Bool :=
  (Nat.gcd (size z) (fastN g) == 1) || cop (emit z) g

/-- A fixed number of Newton steps, followed by an exact interval
    check and the general algorithm for the exceptional case. -/
private def sqrtStep (n x : ℕ) := Nat.div (Nat.add x (Nat.div n x)) 2

private def sqrtSeed (n : ℕ) := 1 <<< (Nat.log2 n / 2 + 1)
def sqrtFast (n : ℕ) : ℕ :=
  let t := sqrtStep n (sqrtStep n (sqrtStep n (sqrtStep n (sqrtStep n (sqrtSeed n)))))
  let y := if n < 4294967296 then t else sqrtStep n (sqrtStep n (sqrtStep n t))
  let z := if Nat.blt n (Nat.mul y y) then Nat.sub y 1 else y
  if z*z ≤ n ∧ n < (z+1)*(z+1) then z else n.sqrt

lemma sqrtFast_eq (n : ℕ) : sqrtFast n = n.sqrt := by
  have h (z : ℕ) : (if z*z ≤ n ∧ n < (z+1)*(z+1) then z else n.sqrt) = n.sqrt := by
    split
    · exact Nat.eq_sqrt.mpr (by assumption)
    · rfl
  unfold sqrtFast
  dsimp only
  apply h

def limit (c : G) (f : Form) (r s : E) (det : E) (n : ℕ) : Bool :=
  let a := sqrtFast (fastN c*64^2)
  let t := 4*a*size det*(n+1)
  let b := 134000*64
  decide (b^3*size (u f r s)+4*134000^3*64^2*(a+1)*size (v f r s)+
    6*t*b^2*size (h f r s)<2*t^3)
def dir (g : G) (f : Form) (r s : E) : Bool :=
  dvs (emit (sq (e g))) (v f r s) && coprime (h f r s) g
def usable (c g : G) : Bool :=
  dvs g (e c) && coprime (e g) 3 && (!dvs dy (e g) || !dvs (dy^6) (e c)) &&
    (!dvs rt (e g) || !dvs (rt^2) (e c)) && (!dvs lf (e g) || !dvs (lf^2) (e c))

def tiny (c : G) (f : Form) (r : G) (k : ℕ) : Bool :=
  let S := 64
  let Cl := sqrtFast (fastN c * S^2)
  let Cu := Cl + 1
  let t := if k = 0 then sqrtFast (8*Cu*S) + 1 else k
  decide (0 < fastN c ∧ 0 < fastN f.a ∧
    2*t^3 < S^3*size (u2 f) + 4*Cl*S^2*fastN f.a + 6*t*S^2*size (m f) ∧
    (8*Cu*S ≤ t^2 ∨
      S^3*size (u f (e r) (e 1)) + 4*Cu*S^2*size (v f (e r) (e 1)) +
      6*t*S^2*size (h f (e r) (e 1)) < 2*t^3))

def proj (a b d g c : ℕ) (r s : ℕ) : Bool :=
  let t := Nat.add (Nat.mul a r) (Nat.mul (Nat.mul 3 b) s)
  let t := Nat.add (Nat.mul t r) (Nat.mul (Nat.mul (Nat.mul 3 d) s) s)
  let t := Nat.add (Nat.mul t r) (Nat.mul g (Nat.pow s 3))
  (Nat.mod t P) == Nat.mod (Nat.mul c c) P

/-- The short lists have the same order as the general disk scan. -/
private def tableCircle : ℕ → List G
  | 0 => [⟨0,0⟩]
  | 1 => [⟨-1,0⟩,⟨0,-1⟩,⟨0,0⟩,⟨0,1⟩,⟨1,0⟩]
  | 2 => [⟨-1,-1⟩,⟨-1,0⟩,⟨-1,1⟩,⟨0,-1⟩,⟨0,0⟩,⟨0,1⟩,⟨1,-1⟩,⟨1,0⟩,⟨1,1⟩]
  | 3 => [⟨-1,-1⟩,⟨-1,0⟩,⟨-1,1⟩,⟨0,-1⟩,⟨0,0⟩,⟨0,1⟩,⟨1,-1⟩,⟨1,0⟩,⟨1,1⟩]
  | 4 => [⟨-2,0⟩,⟨-1,-1⟩,⟨-1,0⟩,⟨-1,1⟩,⟨0,-2⟩,⟨0,-1⟩,⟨0,0⟩,⟨0,1⟩,⟨0,2⟩,⟨1,-1⟩,⟨1,0⟩,⟨1,1⟩,⟨2,0⟩]
  | 5 => [⟨-2,-1⟩,⟨-2,0⟩,⟨-2,1⟩,⟨-1,-2⟩,⟨-1,-1⟩,⟨-1,0⟩,⟨-1,1⟩,⟨-1,2⟩,⟨0,-2⟩,⟨0,-1⟩,⟨0,0⟩,⟨0,1⟩,⟨0,2⟩,⟨1,-2⟩,⟨1,-1⟩,⟨1,0⟩,⟨1,1⟩,⟨1,2⟩,⟨2,-1⟩,⟨2,0⟩,⟨2,1⟩]
  | 6 => [⟨-2,-1⟩,⟨-2,0⟩,⟨-2,1⟩,⟨-1,-2⟩,⟨-1,-1⟩,⟨-1,0⟩,⟨-1,1⟩,⟨-1,2⟩,⟨0,-2⟩,⟨0,-1⟩,⟨0,0⟩,⟨0,1⟩,⟨0,2⟩,⟨1,-2⟩,⟨1,-1⟩,⟨1,0⟩,⟨1,1⟩,⟨1,2⟩,⟨2,-1⟩,⟨2,0⟩,⟨2,1⟩]
  | 7 => [⟨-2,-1⟩,⟨-2,0⟩,⟨-2,1⟩,⟨-1,-2⟩,⟨-1,-1⟩,⟨-1,0⟩,⟨-1,1⟩,⟨-1,2⟩,⟨0,-2⟩,⟨0,-1⟩,⟨0,0⟩,⟨0,1⟩,⟨0,2⟩,⟨1,-2⟩,⟨1,-1⟩,⟨1,0⟩,⟨1,1⟩,⟨1,2⟩,⟨2,-1⟩,⟨2,0⟩,⟨2,1⟩]
  | 8 => [⟨-2,-2⟩,⟨-2,-1⟩,⟨-2,0⟩,⟨-2,1⟩,⟨-2,2⟩,⟨-1,-2⟩,⟨-1,-1⟩,⟨-1,0⟩,⟨-1,1⟩,⟨-1,2⟩,⟨0,-2⟩,⟨0,-1⟩,⟨0,0⟩,⟨0,1⟩,⟨0,2⟩,⟨1,-2⟩,⟨1,-1⟩,⟨1,0⟩,⟨1,1⟩,⟨1,2⟩,⟨2,-2⟩,⟨2,-1⟩,⟨2,0⟩,⟨2,1⟩,⟨2,2⟩]
  | 9 => [⟨-3,0⟩,⟨-2,-2⟩,⟨-2,-1⟩,⟨-2,0⟩,⟨-2,1⟩,⟨-2,2⟩,⟨-1,-2⟩,⟨-1,-1⟩,⟨-1,0⟩,⟨-1,1⟩,⟨-1,2⟩,⟨0,-3⟩,⟨0,-2⟩,⟨0,-1⟩,⟨0,0⟩,⟨0,1⟩,⟨0,2⟩,⟨0,3⟩,⟨1,-2⟩,⟨1,-1⟩,⟨1,0⟩,⟨1,1⟩,⟨1,2⟩,⟨2,-2⟩,⟨2,-1⟩,⟨2,0⟩,⟨2,1⟩,⟨2,2⟩,⟨3,0⟩]
  | 10 => [⟨-3,-1⟩,⟨-3,0⟩,⟨-3,1⟩,⟨-2,-2⟩,⟨-2,-1⟩,⟨-2,0⟩,⟨-2,1⟩,⟨-2,2⟩,⟨-1,-3⟩,⟨-1,-2⟩,⟨-1,-1⟩,⟨-1,0⟩,⟨-1,1⟩,⟨-1,2⟩,⟨-1,3⟩,⟨0,-3⟩,⟨0,-2⟩,⟨0,-1⟩,⟨0,0⟩,⟨0,1⟩,⟨0,2⟩,⟨0,3⟩,⟨1,-3⟩,⟨1,-2⟩,⟨1,-1⟩,⟨1,0⟩,⟨1,1⟩,⟨1,2⟩,⟨1,3⟩,⟨2,-2⟩,⟨2,-1⟩,⟨2,0⟩,⟨2,1⟩,⟨2,2⟩,⟨3,-1⟩,⟨3,0⟩,⟨3,1⟩]
  | _ => []

def disk (n : ℕ) : List G :=
  if n ≤ 10 then tableCircle n else Grid.circle n

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma disk_eq (n : ℕ) : disk n = Grid.circle n := by
  unfold disk
  split
  · interval_cases n <;> decide +kernel
  · rfl

def grid (accept : G → G → Bool) (c : G) (f : Form) (W : Mat) (I J : ℕ) : Bool :=
  let pc := proj (key f.a) (key f.b) (key f.d) (key f.e) (key c)
  (disk I).all fun i => (disk J).all fun j =>
    !pc (x W i j).k (y W i j).k || Grid.point accept c f (W.x i j) (W.y i j)
def grid_check (accept : G → G → Bool) (c : G) (f : Form) (W : Mat) (I J : ℕ) : Bool :=
  limit c f (e W.d) (e W.e) (det W) I && limit c f (e W.a) (e W.b) (det W) J &&
    grid accept c f W I J
def valid (g : G) (f : Form) (L B : Mat) : Bool :=
  decide (emit (det B) = emit (sq (e g))) && dir g f (x L B.a B.b) (y L B.a B.b) &&
    decide (emit (det (compose L B)) ≠ 0)
lemma fastN_eq (z : G) : fastN z = N z := by
  apply Int.ofNat_inj.mp
  change ((z.re.natAbs*z.re.natAbs + z.im.natAbs*z.im.natAbs : ℕ):ℤ) = _
  rw [Nat.cast_add, Int.natAbs_mul_self, Int.natAbs_mul_self, N, GaussianInt.abs_natCast_norm]
  change _ = z.re*z.re - (-1)*z.im*z.im
  ring

private lemma digits (u : E) (hm : u.m < D) :
    ((unpack u % B : ℕ):ℤ) = u.z.re + (D:ℤ) ∧
    ((unpack u / B : ℕ):ℤ) = u.z.im + (D:ℤ) := by
  obtain ⟨h,t,ht⟩ := u.valid
  have hb : (B:ℤ) = 2*(D:ℤ) := by decide
  have hb' : (B:ℤ) ≠ 0 := by decide
  have hu : 0 < (B:ℤ) := by decide
  let r := u.z.re + (D:ℤ)
  let s := u.z.im + (D:ℤ)
  have hr : 0 ≤ r ∧ r < B := by unfold r; omega
  have hs : 0 ≤ s ∧ s < B := by unfold s; omega
  have hlo : 0 ≤ r+(B:ℤ)*s := add_nonneg hr.1 (mul_nonneg hu.le hs.1)
  have hhi : r+(B:ℤ)*s < (P:ℤ) := by
    unfold P
    push_cast
    have hmul := mul_le_mul_of_nonneg_left (show s+1 ≤ (B:ℤ) by omega) hu.le
    linarith
  have hv : (unpack u:ℤ) = r+(B:ℤ)*s := by
    change (((u.k+C) % P : ℕ):ℤ) = _
    rw [Int.natCast_emod,Nat.cast_add,ht]
    rw [show u.z.re+(B:ℤ)*u.z.im+(P:ℤ)*t+(C:ℤ) =
          r+(B:ℤ)*s+(P:ℤ)*t by unfold C r s; push_cast; ring,
        Int.add_mul_emod_self_left,Int.emod_eq_of_lt hlo hhi]
  rw [Int.natCast_emod,Int.natCast_ediv,hv,Int.add_mul_emod_self_left,
    Int.emod_eq_of_lt hr.1 hr.2,Int.add_mul_ediv_left _ _ hb',
    Int.ediv_eq_zero_of_lt hr.1 hr.2,zero_add]
  exact ⟨rfl,rfl⟩

lemma emit_eq (u : E) : emit u = u.z := by
  unfold emit
  split
  · rename_i h
    obtain ⟨hr,hi⟩ := digits u h
    refine Zsqrtd.ext ?_ ?_
    · change ((unpack u % B:ℕ):ℤ) - (D:ℤ) = u.z.re
      exact sub_eq_of_eq_add hr
    · change ((unpack u / B:ℕ):ℤ) - (D:ℤ) = u.z.im
      exact sub_eq_of_eq_add hi
  · rfl

private lemma dist_abs (a b : ℕ) (z : ℤ) (h : (a:ℤ)=z+(b:ℤ)) :
    dist a b=z.natAbs := by
  change a-b+(b-a)=_
  omega

lemma size_eq (u : E) : size u = N u.z := by
  rw [←fastN_eq]
  unfold size
  split
  · rename_i h
    obtain ⟨hr,hi⟩ := digits u h
    dsimp only
    have hr' : dist (Nat.mod (unpack u) B) D = u.z.re.natAbs := dist_abs _ _ _ hr
    have hi' : dist (Nat.div (unpack u) B) D = u.z.im.natAbs := dist_abs _ _ _ hi
    rw [hr',hi']
    rfl
  · rfl

private lemma rem_iff (g z : G) (hn : 0 < N g) :
    N g ∣ (z*star g).re.natAbs ∧ N g ∣ (z*star g).im.natAbs ↔ g ∣ z := by
  unfold N at hn ⊢
  rw [Int.natAbs_dvd_natAbs,Int.natAbs_dvd_natAbs]
  have hg : star g ≠ 0 := by
    simp only [ne_eq,star_eq_zero]
    exact fun h => by rw [h,Zsqrtd.norm_zero] at hn; exact (lt_irrefl _) hn
  constructor
  · rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩
    let w : G := ⟨x,y⟩
    have he : z*star g = (g.norm:G)*w := by
      apply Zsqrtd.ext <;>
        simp only [w,Zsqrtd.re_mul,Zsqrtd.im_mul,Zsqrtd.re_intCast,Zsqrtd.im_intCast,
          mul_zero,zero_mul,add_zero] <;> first | exact hx | exact hy
    refine ⟨w,mul_right_cancel₀ hg ?_⟩
    rw [he,Zsqrtd.norm_eq_mul_conj]
    ring
  · rintro ⟨v,rfl⟩
    rw [show g*v*star g=(g.norm:G)*v by rw [Zsqrtd.norm_eq_mul_conj];ring]
    simp

lemma dvs_eq (g : G) (z : E) : dvs g z = divides g z.z := by
  unfold dvs
  dsimp only
  split
  · rename_i h
    let p := mul z (e (star g))
    obtain ⟨hr,hi⟩ := digits p h.1
    have hr' : dist (Nat.mod (unpack p) B) D = (z.z*star g).re.natAbs := dist_abs _ _ _ hr
    have hi' : dist (Nat.div (unpack p) B) D = (z.z*star g).im.natAbs := dist_abs _ _ _ hi
    apply Bool.eq_iff_iff.mpr
    change ((dist (Nat.mod (unpack p) B) D % fastN g == 0) &&
      (dist (Nat.div (unpack p) B) D % fastN g == 0)) = true ↔ _
    rw [hr',hi',fastN_eq,Bool.and_eq_true,beq_iff_eq,beq_iff_eq,divides_iff,
      ←Nat.dvd_iff_mod_eq_zero,←Nat.dvd_iff_mod_eq_zero]
    exact rem_iff g z.z ((fastN_eq g) ▸ h.2)
  · rfl

lemma coprime_eq (z : E) (g : G) : coprime z g = cop z.z g := by
  simp only [coprime,size_eq,fastN_eq,emit_eq,cop]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,or_self_left]

private def miss (p mask n : ℕ) : Bool :=
  ((mask >>> (n % p)) &&& 1) == 0

private def obstruct (n j : ℕ) : Bool :=
  if j = 0 then n == 0 ||
miss 7 67 n ||
    miss 13 4387 n ||
    miss 19 268675 n ||
    miss 31 1753317655 n ||
    miss 37 71613566275 n ||
    miss 43 7185620863255 n ||
    miss 61 1455791217086302987 n ||
    miss 67 97723657792524436267 n ||
    miss 73 6041388139249378920331 n ||
    miss 79 305393202591304499254531 n ||
    miss 97 79886915695334382210901610755 n ||
    miss 103 6409438875050223577857859282699 n ||
    miss 109 529894126590076699003748065411351 n ||
    miss 127 144390480366845522447407333004847678775 n ||
    miss 139 362783626835797505495711405551784571192643 n ||
    miss 151 1800793591454480341970779146165214289059119883 n
  else decide (j^3<n ∧ n<(j+1)^3)

def fast (c : G) (f : Form) (g : G) (L : Mat) (a b : G) (j : ℕ) : Bool :=
  let r := x L a b
  let s := y L a b
  decide (emit r ≠ 0 ∨ emit s ≠ 0) && dir g f r s && limit c f r s (mul (sq (e g)) (det L)) 0 &&
    obstruct ((fastN c)^2 * (size (v f r s))^2) j
lemma compose_eq (L M : Mat) : compose L M = Grid.compose L M := by
  simp only [compose,emit_eq]
  rfl

lemma limit_eq (c : G) (f : Form) (r s t : E) (n : ℕ) :
    limit c f r s t n = Metric.limit c f r.z s.z t.z n := by
  simp only [limit,size_eq,fastN_eq,sqrtFast_eq]
  rfl

lemma dir_eq (g : G) (f : Form) (r s : E) :
    dir g f r s = direction g f r.z s.z := by
  simp only [dir,dvs_eq,coprime_eq,emit_eq]
  rfl

lemma usable_eq (c g : G) : usable c g = GKlein.Cub.usable c g := by
  simp only [usable,dvs_eq,coprime_eq]
  rfl

lemma tiny_eq (c : G) (f : Form) (r : G) (k : ℕ) :
    tiny c f r k = Tiny.test c f r k := by
  simp only [tiny,size_eq,fastN_eq,sqrtFast_eq]
  rfl

lemma valid_eq (g : G) (f : Form) (L M : Mat) :
    valid g f L M = Grid.valid g f L M := by
  simp only [valid,compose_eq,emit_eq,dir_eq]
  rfl

lemma fast_eq (c : G) (f : Form) (g : G) (L : Mat) (a b : G) (j : ℕ) :
    fast c f g L a b j = Fast.test c f g L a b j := by
  simp only [fast,Fast.test,dir_eq,emit_eq,limit_eq,fastN_eq,size_eq,Metric.np]
  rfl

def straight (c : G) (f : Form) (g a b : G) (j : ℕ) : Bool :=
  let r := e a
  let s := e b
  decide (a ≠ 0 ∨ b ≠ 0) && dir g f r s && limit c f r s (sq (e g)) 0 &&
    obstruct ((fastN c)^2 * (size (v f r s))^2) j

lemma straight_eq (c : G) (f : Form) (g a b : G) (j : ℕ) :
    straight c f g a b j = Fast.test c f g Mat.id a b j := by
  simp only [straight,Fast.test,dir_eq,limit_eq,fastN_eq,size_eq,Metric.np,
    Mat.id,Mat.x,Mat.y,Mat.det,one_mul,zero_mul,add_zero,zero_add,mul_one,sub_zero]
  rfl

private lemma same (a b : E) (he : a.z=b.z) : a.k % P=b.k % P := by
  obtain ⟨α,hα⟩ := a.valid.2
  obtain ⟨β,hβ⟩ := b.valid.2
  apply Int.ofNat_inj.mp
  rw [Int.natCast_emod,Int.natCast_emod,hα,hβ,he,Int.add_mul_emod_self_left,
    Int.add_mul_emod_self_left]

private lemma proj_ok (f : Form) (c : G) (r s : E)
    (h : V f r.z s.z = c^2) :
    proj (key f.a) (key f.b) (key f.d) (key f.e) (key c) r.k s.k = true := by
  have h₁ := same (v f r s) (sq (e c)) h
  have hh : (((key f.a*r.k+3*key f.b*s.k)*r.k+3*key f.d*s.k*s.k)*r.k+
      key f.e*s.k^3) = (v f r s).k := by
    change _ = key f.a*(r.k*(r.k*r.k))+3*key f.b*(r.k*r.k)*s.k+
      3*key f.d*r.k*(s.k*s.k)+key f.e*(s.k*(s.k*s.k))
    ring
  apply beq_iff_eq.mpr
  change (((key f.a*r.k+3*key f.b*s.k)*r.k+3*key f.d*s.k*s.k)*r.k+
      key f.e*s.k^3) % P = (sq (e c)).k % P
  exact hh ▸ h₁

private lemma prefilter (accept : G → G → Bool) (f : Form) (c : G) (W : Mat) (i j : G) :
    (!proj (key f.a) (key f.b) (key f.d) (key f.e) (key c) (x W i j).k (y W i j).k ||
       Grid.point accept c f (W.x i j) (W.y i j)) =
       Grid.point accept c f (W.x i j) (W.y i j) := by
  by_cases h : V f (W.x i j) (W.y i j) = c^2
  · rw [proj_ok f c (x W i j) (y W i j) h]
    simp
  · simp [Grid.point,h]

lemma grid_eq (accept : G → G → Bool) (c : G) (f : Form) (W : Mat) (I J : ℕ) :
    grid accept c f W I J=Grid.test accept c f W I J := by
  simp only [grid,disk_eq,prefilter,Grid.test]

lemma grid_check_eq (accept : G → G → Bool) (c : G) (f : Form) (W : Mat) (I J : ℕ) :
    grid_check accept c f W I J=Grid.check accept c f W I J := by
  simp only [grid_check,grid_eq,limit_eq]
  rfl

def pol (f : Form) (r s t w : E) : E :=
  let a := mul (mul (e f.a) (sq r)) t
  let b := mul (e f.b) (add (mul (sq r) w) (mul (mul (dbl r) s) t))
  let d := mul (e f.d) (add (mul (sq s) t) (mul (mul (dbl s) r) w))
  let g := mul (mul (e f.e) (sq s)) w
  add (add (add a b) d) g

structure R where
  a : E
  b : E
  d : E
  g : E

def raw (L : Mat) (f : Form) : R :=
  let l := e L.a
  let r := e L.b
  let s := e L.d
  let t := e L.e
  ⟨v f l r,tri (pol f l r s t),tri (pol f s t l r),v f s t⟩

def R.val (w : R) (t : G) : E :=
  let i := e t
  let j := e 1
  let x := add (mul w.a i) (mul w.b j)
  let y := add (mul x i) (mul w.d (sq j))
  add (mul y i) (mul w.g (cb j))

def ready (c : G) (f : Form) (A : Cell) (k : Split.Place) (d : G) : Bool :=
  let w := raw A.L f
  (dvs d w.a && dvs d w.b && dvs d w.d && dvs d w.g) &&
    dvs (emit (mul (e d) (e k.pr))) (sq (e c))

def children (c : G) (f : Form) (A : Cell) (k : Split.Place) (d : G) : List Cell :=
  let p := k.pr
  let w := raw A.L f
  let q := emit (mul (e d) (e p))
  let b := k.digits.filterMap fun t =>
    if dvs q (w.val t) then some (⟨compose A.L ⟨p,0,t,1⟩,p⟩ : Cell) else none
  if p=A.prev then b else
  b ++ ((if dvs q w.a then [⟨compose A.L ⟨0,p,1,0⟩,p⟩] else []) ++
         if dvs (emit (mul (e d) (cb (e p)))) (sq (e c))
           then [⟨compose A.L ⟨p,0,0,p⟩,0⟩] else [])

def dead (f : Form) (g d : G) : Bool :=
  decide (fastN d ≠ 1) && dvs d (e g) && dvs d (m f) &&
    dvs d (sub (mul (e f.b) (e f.d)) (mul (e f.a) (e f.e))) &&
    dvs d (sub (sq (e f.d)) (mul (e f.b) (e f.e)))

def third (c : G) (f : Form) (L : Mat) : Bool :=
  dvs 3 (e c) && !dvs 9 (e c) &&
    (!dvs 3 (e f.a) || !dvs 3 (e f.e) ||
     (dvs 3 (h f (e L.a) (e L.b)) && dvs 3 (h f (e L.d) (e L.e)) &&
        dvs 3 (h f (sub (e L.a) (e L.d)) (sub (e L.b) (e L.e)))))

lemma ready_eq (c : G) (f : Form) (A : Cell) (k : Split.Place) (d : G) :
    ready c f A k d = Split.ready c f A k d := by
  simp only [ready,dvs_eq,emit_eq]
  rfl

lemma children_eq (c : G) (f : Form) (A : Cell) (k : Split.Place) (d : G) :
    children c f A k d = Split.children c f A k d := by
  simp only [children,dvs_eq,emit_eq,compose_eq]
  rfl

lemma dead_eq (f : Form) (g d : G) : dead f g d = Reject.dead f g d := by
  simp only [dead,dvs_eq,fastN_eq]
  rfl

lemma third_eq (c : G) (f : Form) (L : Mat) : third c f L = Reject.third c f L := by
  simp only [third,dvs_eq]
  rfl

end GKlein.Cub.Rapid

namespace GKlein.Cub.Narrow

/-- A reduced basis for a strip, and the two resulting bounds on norms. -/
structure Piece where
  B : Mat
  I : ℕ
  J : ℕ

private def cutLimit (u : Box) (a b : G) (n : ℕ) : Bool :=
  decide (2*(Rapid.fastN ((u.t:G)*a-u.r*b)*u.y^2*u.d^2+Rapid.fastN b*(u.s*u.t)^2) <
    u.t^2*(n+1)*u.d^2)

private def testCut (accept : G → G → Bool) (c : G) (f : Form) (W : Mat)
    (u : Box) (z : Piece) : Bool :=
  decide (z.B.det = 1) &&
    (cutLimit u z.B.a z.B.b z.J &&
    ((decide (z.J=0 ∧ z.I=1) || cutLimit u z.B.d z.B.e z.I) &&
    Rapid.grid accept c f (Rapid.compose W z.B) z.I z.J))

def allCuts (accept : G → G → Bool) (c : G) (f : Form) (W : Mat) :
    List Box → List Piece → Bool
  | [],[] => true
  | u::us,z::zs => testCut accept c f W u z && allCuts accept c f W us zs
  | _,_ => false

private theorem detBound {r s : G} {u : Box} (hu : InBox r s u) {a b : G}
    {n : ℕ} (h : cutLimit u a b n=true) : N (a*s-b*r) ≤ n := by
  unfold cutLimit at h
  simp only [Rapid.fastN_eq] at h
  have hw := lt_of_le_of_lt (boxBound r s u hu a b) (of_decide_eq_true h)
  by_contra! hn
  exact hw.not_ge (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hn))

private theorem cut_sound {c x : G} {f : Form} {p q : G} (h : Data c x f p q)
    {W : Mat} {r s : G} (hp : p=W.x r s) (hq : q=W.y r s)
    (hc : IsCoprime r s) {u : Box} (hu : InBox r s u)
    {accept : G → G → Bool} {z : Piece}
    (hz : testCut accept c f W u z=true) : accept c x=true := by
  simp only [testCut,Rapid.grid_eq,Rapid.compose_eq,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hz
  obtain ⟨hd,h1,h2,ht⟩ := hz
  let i := z.B.e*r-z.B.d*s
  let j := z.B.a*s-z.B.b*r
  have hr : r=z.B.a*i+z.B.d*j := by
    calc
      r = z.B.det*r := by rw [hd,one_mul]
      _ = _ := by unfold Mat.det i j;ring
  have hs : s=z.B.b*i+z.B.e*j := by
    calc
      s = z.B.det*s := by rw [hd,one_mul]
      _ = _ := by unfold Mat.det i j;ring
  have hj : N j ≤ z.J := detBound hu h1
  have hi : N i ≤ z.I := by
    rcases h2 with ⟨hj0,hi⟩|h2
    · have hj' : j=0 := by
        by_contra hn
        have hn' := (Metric.nz _).mpr hn
        omega
      rw [hj',mul_zero,add_zero] at hr hs
      have unit : IsUnit i := hc.isUnit_of_dvd'
        ⟨z.B.a,hr.trans (mul_comm _ _)⟩ ⟨z.B.b,hs.trans (mul_comm _ _)⟩
      rw [hi]
      exact (show N i=1 from Zsqrtd.norm_eq_one_iff.mpr unit).le
    · rw [show i = -(z.B.d*s-z.B.e*r) by unfold i;ring]
      simpa only [N,Zsqrtd.norm_neg] using detBound hu h2
  refine Grid.test_sound h (i:=i) (j:=j) ?_ ?_ hi hj ht
  · rw [hp,hr,hs]
    unfold Grid.compose Mat.sub Mat.x Mat.y
    ring
  · rw [hq,hr,hs]
    unfold Grid.compose Mat.sub Mat.y Mat.x
    ring

theorem cuts_sound {c x : G} {f : Form} {p q : G} (h : Data c x f p q)
    {W : Mat} {r s : G} (hp : p=W.x r s) (hq : q=W.y r s)
    (hc : IsCoprime r s) {u : Box} (hu : InBox r s u)
    {accept : G → G → Bool} {us : List Box} {zs : List Piece} (hm : u ∈ us)
    (ht : allCuts accept c f W us zs=true) : accept c x=true := by
  induction us generalizing zs with
  | nil => simp at hm
  | cons w ws ih =>
    cases zs with
    | nil => contradiction
    | cons z zs =>
      simp only [allCuts,Bool.and_eq_true] at ht
      rcases List.mem_cons.mp hm with he | hm
      · subst w
        exact cut_sound h hp hq hc hu ht.1
      · exact ih hm ht.2

end GKlein.Cub.Narrow
