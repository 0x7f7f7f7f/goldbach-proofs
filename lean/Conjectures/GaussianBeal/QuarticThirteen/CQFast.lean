import Conjectures.GaussianBeal.QuarticThirteen.CQDirections
import Conjectures.GaussianBeal.QuarticThirteen.CQCandidates
namespace QuarticOdd.Code

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
abbrev Item := G × Form

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def Closed (x : Item) : Prop :=
  ∀ (p q : G), Tight 6 x.1 x.2 p q → 2≤N x.1 → N x.1 ^ 13 < 2^194 → False

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def field (n a w : ℕ) : G :=
  ⟨(((n >>> a) % 2^w:ℕ):ℤ) - ((2^(w-1):ℕ):ℤ),
    (((n >>> (a+w)) % 2^w:ℕ):ℤ) - ((2^(w-1):ℕ):ℤ)⟩

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def itemAt (word i : ℕ) : Item :=
  let m := word >>> (96*i)
  (field m 0 10,⟨field m 20 8,field m 36 8,field m 52 10,field m 72 12⟩)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def Smaller (word len : ℕ) : Prop := ∀ i : ℕ, i < len → Closed (itemAt word i)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def same (x y : Item) : Bool :=
  decide (x.1=y.1 ∧ x.2.a=y.2.a ∧ x.2.b=y.2.b ∧ x.2.d=y.2.d ∧ x.2.e=y.2.e)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem same_ok {x y : Item} (h : same x y=true) : x=y := by
  rcases x with ⟨x,⟨a,b,d,e⟩⟩
  rcases y with ⟨y,⟨a',b',d',e'⟩⟩
  simp only [same,decide_eq_true_eq] at h
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h
  rfl

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def expensive (c : G) (f : Form) (D W : ℕ) : Bool :=
  decide (N c ≤ D^2 ∧ 8*D ≤ W^2 ∧
    16*D^2*W < D*N (U2 f) + 4*N c*N f.a + 6*D*W*N (M f))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem expensive_ok {c p q : G} {f : Form} {D W : ℕ} (h : Tight 6 c f p q)
    (u : expensive c f D W=true) : False := by
  simp only [expensive,decide_eq_true_eq] at u
  exact u.2.2.not_ge (h.cost D W u.1 u.2.1)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def dead (c : G) (f : Form) (d : G) : Bool :=
  decide (N d ≠ 1) && divides d c && divides d (M f) &&
        divides d (f.b*f.d-f.a*f.e) && divides d (f.d^2-f.b*f.e)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem dead_ok {c p q d : G} {f : Form} (h : Tight 6 c f p q)
    (u : dead c f d=true) : False := by
  simp only [dead,Bool.and_eq_true,decide_eq_true_eq] at u
  obtain ⟨⟨⟨⟨hu,hc⟩,hm⟩,hb⟩,he⟩ := u
  have hd : d ∣ H f p q := by
    unfold H
    exact dvd_add
      (dvd_add (dvd_mul_of_dvd_left (divides_ok hm) _)
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (divides_ok hb) _) _))
      (dvd_mul_of_dvd_left (divides_ok he) _)
  exact hu (Zsqrtd.norm_eq_one_iff.mpr (h.cop.isUnit_of_dvd' hd (divides_ok hc)))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def checkOne (x : Item) (word len n : ℕ) : ℕ → Bool
  | 0 => quick 6 x.1 x.2 ⟨field n 0 27,field n 54 27⟩ (field n 108 9) ((n>>>126) % 2^24)
  | 1 => dead x.1 x.2 (field n 0 5)
  | 2 => expensive x.1 x.2 (n % 256) ((n>>>8) % 64)
  | 3 => Root.check 6 x.1 x.2 (field n 0 4) (field n 8 4) (field n 16 4)
          (field n 24 7) (field n 38 7) (field n 52 7) ((n>>>66) % 8)
  | 4 => Lines.covered x.1 x.2 []
  | _ => decide (n % 256 < len) && same x (itemAt word (n % 256))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem checkOne_ok (x : Item) {word len : ℕ} (h : Smaller word len)
    (n k : ℕ) (ok : checkOne x word len n k = true) : Closed x := by
  intro p q u hc ha
  match k with
  | 0 => exact quick_ok u ha (by simpa only [checkOne] using ok)
  | 1 => exact dead_ok u (by simpa only [checkOne] using ok)
  | 2 => exact expensive_ok u (by simpa only [checkOne] using ok)
  | 3 => exact Root.sound u ha hc (by simpa only [checkOne] using ok)
  | 4 => exact Lines.zero (by decide) u.toHit (by simpa only [checkOne] using ok)
  | k+5 =>
    simp only [checkOne,Bool.and_eq_true,decide_eq_true_eq] at ok
    have v : Closed x := (same_ok ok.2).symm ▸ h _ ok.1
    exact v p q u hc ha

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def width : ℕ → ℕ
  | 0 => 150
  | 1 => 10
  | 2 => 14
  | 3 => 69
  | 4 => 0
  | _ => 8

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def check (word len : ℕ) : List Item → ℕ → Bool
  | [], n => decide (n=0)
  | x::xs, n =>
    let t := n % 8
    checkOne x word len (n>>>3) t && check word len xs (n >>> (3+width t))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem sound {word len : ℕ} (h : Smaller word len)
    (xs : List Item) (n : ℕ) (ok : check word len xs n=true) :
    ∀ x∈xs, Closed x := by
  induction xs generalizing n with
  | nil => simp
  | cons x xs ih =>
    rw [check] at ok
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    intro y hy
    rcases List.mem_cons.mp hy with rfl|e
    · exact checkOne_ok y h _ _ a
    · exact ih _ b _ e
end QuarticOdd.Code
