import Conjectures.GaussianBeal.KleinFull.Metric

namespace GKlein.Cub
open GKlein.Cub.Metric

/-- Entries are listed one column at a time. -/
structure Mat where
  a : G
  b : G
  d : G
  e : G

namespace Mat

def id : Mat := ⟨1,0,0,1⟩
def x (L : Mat) (r s : G) := L.a*r+L.d*s
def y (L : Mat) (r s : G) := L.b*r+L.e*s
def det (L : Mat) : G := L.a*L.e-L.b*L.d
def sub (L : Mat) (a b d e : G) : Mat := ⟨L.x a b,L.y a b,L.x d e,L.y d e⟩
def inL (L : Mat) (p q : G) : Prop := ∃ i j : G, p=L.x i j ∧ q=L.y i j

theorem closed {L : Mat} {p q : G} (h : L.inL p q) (r s : G) :
    L.det ∣ p*L.y r s-q*L.x r s := by
  obtain ⟨i,j,rfl,rfl⟩ := h
  exact ⟨i*s-j*r,by unfold det x y;ring⟩

end Mat

def quot (z t : G) : G :=
  let v := z*star t
  ⟨v.re/t.norm,v.im/t.norm⟩

def divides (t z : G) : Bool := decide (z=t*quot z t)

lemma divides_iff {t z : G} : divides t z=true ↔ t ∣ z := by
  rw [divides,decide_eq_true_eq]
  refine ⟨fun h => ⟨_,h⟩,?_⟩
  rintro ⟨y,rfl⟩
  by_cases ht : t=0
  · simp [ht]
  have hn : t.norm ≠ 0 := mt GaussianInt.norm_eq_zero.mp ht
  have he : (t*y)*star t = y*(t.norm:G) := by
    rw [Zsqrtd.norm_eq_mul_conj];ring
  have hy : quot (t*y) t = y := by
    unfold quot
    rw [he]
    apply Zsqrtd.ext <;>
      simp only [Zsqrtd.re_mul,Zsqrtd.im_mul,Zsqrtd.re_intCast,Zsqrtd.im_intCast,
        mul_zero,add_zero,zero_add,Int.mul_ediv_cancel _ hn]
  rw [hy]

lemma norm_cop {c x : G} (h : Nat.gcd (N x) (N c) = 1) : IsCoprime x c := by
  have ht := Nat.gcd_eq_gcd_ab (N x) (N c)
  rw [h,Nat.cast_one] at ht
  have hx : (N x : ℤ) = x.norm := GaussianInt.abs_natCast_norm x
  have hc : (N c : ℤ) = c.norm := GaussianInt.abs_natCast_norm c
  rw [hx,hc] at ht
  have hh := congrArg (fun u : ℤ => (u:G)) ht
  rw [Int.cast_one,Int.cast_add,Int.cast_mul,Int.cast_mul,
    Zsqrtd.norm_eq_mul_conj,Zsqrtd.norm_eq_mul_conj] at hh
  refine ⟨(Nat.gcdA (N x) (N c) : G)*star x,(Nat.gcdB (N x) (N c) : G)*star c,?_⟩
  linear_combination -hh

private def near (z t : G) : G :=
  let v := z*star t
  ⟨(2*v.re+t.norm)/(2*t.norm),(2*v.im+t.norm)/(2*t.norm)⟩

private def euclid : ℕ → G → G → Bool
  | 0,_,_ => false
  | n+1,x,y => if N y = 1 then true else if y = 0 then false else euclid n y (x-y*near x y)

private theorem good_euclid {x y : G} {n : ℕ} (h : euclid n x y=true) : IsCoprime x y := by
  induction n generalizing x y with
  | zero => simp [euclid] at h
  | succ n ih =>
    rw [euclid] at h
    split at h
    · rename_i he
      exact norm_cop (by rw [he,Nat.gcd_one_right])
    split at h
    · contradiction
    obtain ⟨a,b,hb⟩ := ih h
    exact ⟨b,a-b*near x y,by linear_combination hb⟩

def cop (x y : G) : Bool :=
  decide (Nat.gcd (N x) (N y)=1) || euclid 26 x y

theorem cop_ok {x y : G} (h : cop x y=true) : IsCoprime x y := by
  simp only [cop,Bool.or_eq_true] at h
  rcases h with h | h
  · exact norm_cop (of_decide_eq_true h)
  · exact good_euclid h

def usable (c g : G) : Bool :=
  divides g c && cop g 3 && (!divides dy g || !divides (dy^6) c) &&
    (!divides rt g || !divides (rt^2) c) && (!divides lf g || !divides (lf^2) c)

lemma usable_ok {c g : G} (h : usable c g=true) : Usable c g := by
  simp only [usable,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',Bool.eq_false_iff,Ne,
    divides_iff] at h
  exact ⟨h.1.1.1.1,cop_ok h.1.1.1.2,h.1.1.2,h.1.2,h.2⟩

lemma cross (f : Form) (p q r s : G) :
    (p*s-q*r)*(Disc f*(p*s-q*r)^2 + 3*H f p q*H f r s) =
      J f p q*V f r s-J f r s*V f p q := by
  unfold J Disc V H
  ring

def Matched (c x g : G) : Prop := g ∣ c ∧ IsCoprime g 3 ∧ IsCoprime x g

lemma onLine {c x : G} {f : Form} {p q : G} (h : Data c x f p q)
    {g r s : G} (hg : Matched c x g)
    (hv : g^2 ∣ V f r s) (hw : IsCoprime (H f r s) g) :
    g^2 ∣ p*s-q*r := by
  have he : g^2 ∣ (p*s-q*r)*(Disc f*(p*s-q*r)^2+3*H f p q*H f r s) := by
    rw [cross,h.value]
    exact dvd_sub (dvd_mul_of_dvd_right hv _) (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hg.1 2) _)
  rw [h.dc,h.hess] at he
  have hc : IsCoprime g (3*x*H f r s) :=
    (hg.2.1.mul_right hg.2.2.symm).mul_right hw.symm
  have hh : IsCoprime g (4*c*(p*s-q*r)^2+3*x*H f r s) := by
    obtain ⟨u,v,huv⟩ := hc
    obtain ⟨k,hk⟩ := hg.1
    exact ⟨u-v*4*k*(p*s-q*r)^2,v,by linear_combination huv + 4*v*(p*s-q*r)^2*hk⟩
  exact hh.pow_left.dvd_of_dvd_mul_right he

def direction (g : G) (f : Form) (r s : G) : Bool :=
  divides (g^2) (V f r s) && cop (H f r s) g

lemma crossDiv {c x : G} {f : Form} {p q : G} (h : Data c x f p q)
    {g : G} (hg : Matched c x g) {L : Mat} (hl : L.inL p q)
    (hd : IsCoprime g L.det) (a b : G) (hz : direction g f (L.x a b) (L.y a b) = true) :
    g^2*L.det ∣ p*L.y a b-q*L.x a b := by
  simp only [direction,Bool.and_eq_true] at hz
  obtain ⟨hv,hw⟩ := hz
  exact hd.pow_left.mul_dvd (onLine h hg (divides_iff.mp hv) (cop_ok hw)) (Mat.closed hl a b)

lemma crossZero {c x : G} {f : Form} {p q : G} (h : Data c x f p q)
    {g : G} (hg : Matched c x g) {L : Mat} (hl : L.inL p q)
    (hd : IsCoprime g L.det) (a b : G)
    (hz : direction g f (L.x a b) (L.y a b)=true)
    (hb : limit c f (L.x a b) (L.y a b) (g^2*L.det) 0=true) :
    p*L.y a b-q*L.x a b = 0 := by
  have h1 := limit_sound h _ _ _ _ hb
  have h2 := crossDiv h hg hl hd a b hz
  rw [zero_add,mul_one] at h1
  by_contra hn
  obtain ⟨w,hw⟩ := h2
  exact h1.not_ge (Nat.le_of_dvd ((nz _).mpr hn) ⟨N w,by rw [hw,nm]⟩)

end GKlein.Cub
