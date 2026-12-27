import Conjectures.GaussianBeal.QuarticThirteen.CQHard
namespace QuarticOdd.Hard
open Code

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def num (n j w : ℕ) : ℕ := (n >>> j) % 2^w

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def readGrid (n : ℕ) : Grid.Cert :=
  ⟨field n 0 31,field n 62 31,field n 124 31,field n 186 31,num n 248 3,num n 251 3⟩

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def gridSeq : ℕ → ℕ → List Grid.Cert
  | 0,_ => []
  | k+1,n => readGrid n :: gridSeq k (n>>>254)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def cuts : ℕ → ℕ → List ℕ
  | 0,_ => []
  | k+1,n => n % 2^18 :: cuts k (n>>>18)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def readWindows (c : G) (n : ℕ) : (Windows.Cert × List Grid.Cert) × ℕ :=
  let maj : Windows.Major := ⟨num n 0 4,num n 4 6,num n 10 7,num n 17 12,num n 29 7⟩
  let x := num n 723 3
  let y := num n 726 3
  let z := num n 729 3
  let L := x+y+z
  let ws : Windows.Pack := ⟨num n 36 18, N c^3, 2^92,
    field n 54 100, field n 254 100, field n 454 100,
    num n 654 23 * 2^76,num n 677 23 * 2^76,num n 700 23 * 2^76,64,2^104,2^200,
    cuts x (n>>>732),cuts y (n >>> (732+18*x)),cuts z (n >>> (732+18*(x+y)))⟩
  let rest := n >>> (732+18*L)
  ((⟨maj,some ws⟩,gridSeq (L+1) rest),rest >>> (254*(L+1)))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def readAct (c : G) (n : ℕ) : Action × ℕ :=
  let w : Ray := ⟨field n 0 27,field n 54 27⟩
  let i := field n 108 9
  if num n 126 1 = 0 then
    let y : Ray := ⟨field n 127 27,field n 181 27⟩
    (⟨w,i,.inl (y,num n 235 24)⟩,n>>>259)
  else
    let q := readWindows c (n>>>127)
    (⟨w,i,.inr q.1⟩,q.2)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def many (c : G) : ℕ → ℕ → List Action × ℕ
  | 0,n => ([],n)
  | k+1,n =>
    let q := readAct c n
    let d := many c k q.2
    (q.1::d.1,d.2)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def probe (x : Item) (n : ℕ) : Bool × ℕ :=
  if n % 4=0 then
    let r := readAct x.1 (n>>>2)
    (single x.1 x.2 r.1,r.2)
  else
    let r := many x.1 (n % 4) (n>>>2)
    (triple x.1 (Root.div3 (x.1^6)) x.2 r.1,r.2)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem probe_ok (x : Item) (n : ℕ) (h : (probe x n).1=true) : Closed x := by
  intro p q hit h2 hC
  have hc : x.1 ≠ 0 := by
    intro e
    rw [e] at h2
    exact (by decide : ¬2≤N 0) h2
  unfold probe at h
  split at h
  · exact single_sound hit hC hc h
  · exact triple_sound _ hit hC hc h

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def validate (word : ℕ) : ℕ → ℕ → ℕ → Bool
  | _,0,n => decide (n=0)
  | start,k+1,n =>
    let t := probe (itemAt word start) n
    t.1 && validate word (start+1) k t.2

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def Section (word a b : ℕ) := ∀ i, a ≤ i → i<b → Closed (itemAt word i)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem validate_ok (word a k n : ℕ) (h : validate word a k n=true) : Section word a (a+k) := by
  induction k generalizing a n with
  | zero =>
    intro i h1 h2
    omega
  | succ k ih =>
    rw [validate] at h
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp h
    intro i h1 h2
    rcases eq_or_lt_of_le h1 with e|e
    · subst i;exact probe_ok _ n l
    · exact ih (a+1) _ r i e (by omega)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem part (word a b n : ℕ) (h : validate word a (b-a) n=true) : Section word a b := by
  intro i hl hu
  exact validate_ok word a (b-a) n h i hl (by omega)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem glue {word a b c : ℕ} (u : Section word a b) (v : Section word b c) :
    Section word a c := by
  intro i l h
  rcases Nat.lt_or_ge i b with e|e
  · exact u i l e
  · exact v i e h

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem finish {word n : ℕ} (h : Section word 0 n) : Smaller word n :=
  fun i hi => h i (Nat.zero_le _) hi

end QuarticOdd.Hard
