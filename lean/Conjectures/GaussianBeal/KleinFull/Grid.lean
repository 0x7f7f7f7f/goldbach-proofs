import Conjectures.GaussianBeal.KleinFull.Lattice

namespace GKlein.Cub

namespace Grid
open Metric

def compose (L B : Mat) : Mat := L.sub B.a B.b B.d B.e

def valid (g : G) (f : Form) (L B : Mat) : Bool :=
  decide (B.det = g^2) && direction g f (L.x B.a B.b) (L.y B.a B.b) &&
    decide ((compose L B).det ≠ 0)

private theorem second (f : Form) (p q a b d e : G) {u : G}
    (hu : IsCoprime (H f a b) u) (hv : u ∣ p*b-q*a) (hw : u ∣ a*e-b*d) :
    u ∣ p*e-q*d := by
  have h₁ : u ∣ (p*e-q*d)*a := by
    rw [show (p*e-q*d)*a=(p*b-q*a)*d+(a*e-b*d)*p by ring]
    exact dvd_add (dvd_mul_of_dvd_left hv _) (dvd_mul_of_dvd_left hw _)
  have h₂ : u ∣ (p*e-q*d)*b := by
    rw [show (p*e-q*d)*b=(p*b-q*a)*e+(a*e-b*d)*q by ring]
    exact dvd_add (dvd_mul_of_dvd_left hv _) (dvd_mul_of_dvd_left hw _)
  apply hu.symm.dvd_of_dvd_mul_right
  rw [show (p*e-q*d)*H f a b=
      (p*e-q*d)*a*((f.b^2-f.a*f.d)*a+(f.b*f.d-f.a*f.e)*b)+
         (p*e-q*d)*b*((f.d^2-f.b*f.e)*b) by unfold H;ring]
  exact dvd_add (dvd_mul_of_dvd_left h₁ _) (dvd_mul_of_dvd_left h₂ _)

theorem member {c x : G} {f : Form} {p q g : G} (h : Data c x f p q)
    (hg : Matched c x g) {L : Mat} (hl : L.inL p q) (hd : IsCoprime g L.det)
    {B : Mat} (hh : valid g f L B=true) : (compose L B).inL p q := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at hh
  obtain ⟨⟨he,hdir⟩,hn⟩ := hh
  let W := compose L B
  have ht : W.det=g^2*L.det := by
    rw [←he]
    unfold W compose Mat.det Mat.sub Mat.x Mat.y
    ring
  have h₁ : W.det ∣ p*W.b-q*W.a := by
    rw [ht]
    exact crossDiv h hg hl hd B.a B.b hdir
  have h₂ : W.det ∣ p*W.e-q*W.d := by
    have ha : g^2 ∣ W.det := ⟨_,ht⟩
    rw [ht]
    apply hd.pow_left.mul_dvd _ (Mat.closed hl B.d B.e)
    simp only [direction,Bool.and_eq_true] at hdir
    exact second f p q W.a W.b W.d W.e (cop_ok hdir.2).pow_right
      (ha.trans h₁) ha
  obtain ⟨j,hj⟩ := h₁
  obtain ⟨i,hi⟩ := h₂
  change W.inL p q
  change W.det≠0 at hn
  refine ⟨i,-j,mul_left_cancel₀ hn ?_,mul_left_cancel₀ hn ?_⟩
  · calc
      W.det * p = W.a*(p*W.e-q*W.d)-W.d*(p*W.b-q*W.a) := by unfold Mat.det;ring
      _ = W.det * W.x i (-j) := by rw [hi,hj];unfold Mat.x;ring
  · calc
      W.det * q = W.b*(p*W.e-q*W.d)-W.e*(p*W.b-q*W.a) := by unfold Mat.det;ring
      _ = W.det * W.y i (-j) := by rw [hi,hj];unfold Mat.y;ring

private def axis (m : ℕ) : List ℤ :=
  (List.range (2*m+1)).map fun (i : ℕ) => (i : ℤ) - (m : ℤ)

private theorem memAxis (x : ℤ) (m : ℕ) (h : x.natAbs ≤ m) : x ∈ axis m := by
  unfold axis
  rw [List.mem_map]
  refine ⟨(x + (m : ℤ)).toNat, List.mem_range.mpr ?_, ?_⟩ <;> omega

def circle (n : ℕ) : List G :=
  let l := axis n.sqrt
  (l.flatMap fun i => l.map fun j => (⟨i,j⟩ : G)).filter fun z => decide (N z ≤ n)

theorem inCircle (x : G) (n : ℕ) (h : N x ≤ n) : x ∈ circle n := by
  have hs := h
  rw [N, GaussianInt.natAbs_norm_eq] at hs
  have hr : x.re.natAbs ≤ n.sqrt := Nat.le_sqrt.mpr (by omega)
  have hi : x.im.natAbs ≤ n.sqrt := Nat.le_sqrt.mpr (by omega)
  unfold circle
  refine List.mem_filter.mpr ⟨?_, decide_eq_true h⟩
  refine List.mem_flatMap.mpr ⟨x.re, memAxis _ _ hr, ?_⟩
  exact List.mem_map.mpr ⟨x.im, memAxis _ _ hi, rfl⟩


def point (accept : G → G → Bool) (c : G) (f : Form) (p q : G) : Bool :=
  if V f p q=c^2 then
    let x := H f p q
    if N x ≤ 63000^2 then accept c x else true
  else true

def test (accept : G → G → Bool) (c : G) (f : Form) (W : Mat) (I J : ℕ) : Bool :=
  (circle I).all fun i => (circle J).all fun j =>
    point accept c f (W.x i j) (W.y i j)

def check (accept : G → G → Bool) (c : G) (f : Form) (W : Mat) (I J : ℕ) : Bool :=
  limit c f W.d W.e W.det I && limit c f W.a W.b W.det J && test accept c f W I J

theorem test_sound {c x : G} {f : Form} {p q i j : G} (h : Data c x f p q)
    {W : Mat} (hp : p=W.x i j) (hq : q=W.y i j) {I J : ℕ}
    (hi : N i ≤ I) (hj : N j ≤ J) {accept : G → G → Bool}
    (ht : test accept c f W I J=true) : accept c x=true := by
  have hz := List.all_eq_true.mp (List.all_eq_true.mp ht i (inCircle _ _ hi))
      j (inCircle _ _ hj)
  rw [← hp,← hq] at hz
  simpa only [point,h.value,h.hess,if_true,if_pos h.xx] using hz

theorem sound {c x : G} {f : Form} {p q : G} (h : Data c x f p q)
    {W : Mat} (hw : W.inL p q) {I J : ℕ} {accept : G → G → Bool}
    (ht : check accept c f W I J=true) : accept c x=true := by
  obtain ⟨i,j,hp,hq⟩ := hw
  simp only [check,Bool.and_eq_true] at ht
  have hi := limit_sound h _ _ _ _ ht.1.1
  have hj := limit_sound h _ _ _ _ ht.1.2
  rw [hp,hq,show W.x i j*W.e-W.y i j*W.d = W.det*i by unfold Mat.x Mat.y Mat.det;ring,nm] at hi
  rw [hp,hq,show W.x i j*W.b-W.y i j*W.a = -(W.det*j) by unfold Mat.x Mat.y Mat.det;ring,
      show N (-(W.det*j))=N (W.det*j) by simp [N],nm] at hj
  exact test_sound h hp hq (Nat.le_of_lt_succ (lt_of_mul_lt_mul_left hi (Nat.zero_le _)))
    (Nat.le_of_lt_succ (lt_of_mul_lt_mul_left hj (Nat.zero_le _))) ht.2

end Grid
end GKlein.Cub
