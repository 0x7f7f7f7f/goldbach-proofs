import Conjectures.GaussianBeal.KleinFull.NarrowBoxes

namespace GKlein.Cub.Narrow

open GKlein.Cub.Metric

private def localRaw (W : Mat) (f : Form) : Split.Raw :=
  let v := Rapid.raw W f
  ⟨Rapid.emit v.a,Rapid.emit v.b,Rapid.emit v.d,Rapid.emit v.g⟩

private lemma localRaw_eq (W : Mat) (f : Form) : localRaw W f = Split.raw W f := by
  simp only [localRaw,Rapid.emit_eq]
  rfl

/-- Divide the full cubic on the given lattice by the target c².
    The four equalities in exactScale validate the quotients. -/
private def reduced (c : G) (f : Form) (W : Mat) : Split.Raw :=
  let R := localRaw W f
  let D := c^2
  ⟨quot R.a D,quot R.b D,quot R.d D,quot R.e D⟩

private def exactScale (c : G) (f : Form) (W : Mat) (F : Split.Raw) : Bool :=
  let R := localRaw W f
  decide (R.a=c^2*F.a ∧ R.b=c^2*F.b ∧ R.d=c^2*F.d ∧ R.e=c^2*F.e)

private theorem scale_ok {c x : G} {f : Form} {p q : G} (h : Data c x f p q)
    {W : Mat} {F : Split.Raw} (he : exactScale c f W F=true)
    {i j : G} (hp : p=W.x i j) (hq : q=W.y i j) : F.val i j=1 := by
  simp only [exactScale,localRaw_eq,decide_eq_true_eq] at he
  obtain ⟨ha,hb,hd,he⟩ := he
  have hfn : c ≠ 0 := (nz _).mp h.hc
  apply mul_left_cancel₀ (pow_ne_zero 2 hfn)
  calc
    c^2*F.val i j = (Split.raw W f).val i j := by
      unfold Split.Raw.val
      rw [ha,hb,hd,he]
      ring
    _ = V f p q := by
      rw [hp,hq]
      unfold Split.Raw.val Split.raw Split.pol V Mat.x Mat.y
      ring
    _ = _ := by rw [h.value,mul_one]

private theorem prim {F : Split.Raw} {i j : G} (he : F.val i j=1) :
    IsCoprime i j := by
  exact ⟨(F.a*i+F.b*j)*i+F.d*j^2,F.e*j^2,by unfold Split.Raw.val at he;linear_combination he⟩

private theorem axes {F : Split.Raw} {i j : G} (he : F.val i j=1)
    (ha : F.a=0 ∧ F.e=0) : N i ≤ 1 ∧ N j ≤ 1 := by
  unfold Split.Raw.val at he
  rw [ha.1,ha.2] at he
  have hi : IsUnit i := isUnit_of_dvd_one ⟨F.b*j*i+F.d*j^2,by linear_combination -he⟩
  have hj : IsUnit j := isUnit_of_dvd_one ⟨F.b*i^2+F.d*i*j,by linear_combination -he⟩
  exact ⟨(show N i=1 from Zsqrtd.norm_eq_one_iff.mpr hi).le,
    (show N j=1 from Zsqrtd.norm_eq_one_iff.mpr hj).le⟩

private theorem unit_i {i j : G} (h : IsCoprime i j) (hj : N j ≤ 0) : N i ≤ 1 := by
  have hz : j=0 := by
    by_contra hn
    exact (nz _).mpr hn |>.not_ge hj
  have hi := h.isUnit_of_dvd' (dvd_refl i) (show i ∣ j by rw [hz];exact dvd_zero i)
  exact (show N i=1 from Zsqrtd.norm_eq_one_iff.mpr hi).le

private theorem first {c x : G} {f : Form} {p q : G} (h : Data c x f p q)
    {W : Mat} {i j : G} (hp : p=W.x i j) (hq : q=W.y i j)
    {m : ℕ} (ht : limit c f W.d W.e W.det m=true) : N i ≤ m := by
  have hi := limit_sound h _ _ _ _ ht
  rw [hp,hq,show W.x i j*W.e-W.y i j*W.d=W.det*i by unfold Mat.x Mat.y Mat.det;ring,
    nm] at hi
  exact Nat.le_of_lt_succ (lt_of_mul_lt_mul_left hi (Nat.zero_le _))

private theorem second {c x : G} {f : Form} {p q : G} (h : Data c x f p q)
    {W : Mat} {i j : G} (hp : p=W.x i j) (hq : q=W.y i j)
    {m : ℕ} (ht : limit c f W.a W.b W.det m=true) : N j ≤ m := by
  have hj := limit_sound h _ _ _ _ ht
  rw [hp,hq,show W.x i j*W.b-W.y i j*W.a = -(W.det*j) by unfold Mat.x Mat.y Mat.det;ring,
    show N (-(W.det*j))=N (W.det*j) by simp [N],nm] at hj
  exact Nat.le_of_lt_succ (lt_of_mul_lt_mul_left hj (Nat.zero_le _))

private def bits (k n : ℕ) : ℕ × ℕ := (n % 2^k,n >>> k)

private def readG (k n : ℕ) : G × ℕ :=
  let (r,n) := bits (k+1) n
  let (s,n) := bits (k+1) n
  (⟨(r:ℤ)-↑(2^k:ℕ),(s:ℤ)-↑(2^k:ℕ)⟩,n)

private def many {α : Type} (read : ℕ → α × ℕ) : ℕ → ℕ → List α × ℕ
  | 0,n => ([],n)
  | i+1,n =>
    let (v,n) := read n
    let (vs,n) := many read i n
    (v::vs,n)

private def steps (J n : ℕ) : List ℕ × ℕ :=
  let (k,n) := bits 5 n
  let (xs,n) := many (bits 10) k n
  (xs ++ [J],n)

private def piece (n : ℕ) : Piece × ℕ :=
  let (w,n) := bits 5 n
  let (a,n) := readG w n
  let (b,n) := readG w n
  let (r,n) := readG w n
  let d := if a = 0 then quot (-1) b else r
  let e := if a = 0 then r else quot (1+b*d) a
  let (tag,n) := bits 1 n
  let (i,n) := if tag = 0 then (1,n) else bits 8 n
  let (j,n) := if tag = 0 then (0,n) else bits 8 n
  (⟨⟨a,b,d,e⟩,i,j⟩,n)

private def step (f : Split.Raw) (t x : G) : G :=
  x - quot (((f.a*x+f.b*t)*x+f.d*t*t)*x+f.e*t^3)
      ((3*f.a*x+2*f.b*t)*x+f.d*t*t)

private def refineRoot (f : Split.Raw) (t : ℕ) (k : ℕ) (x : G) : G :=
  let b := if k = 0 then 11 else if k = 1 then 19 else if k = 2 then 28 else 40
  let x := x*((t >>> b : ℕ):G)
  let x := step f t (step f t (step f t x))
  if k = 3 then step f t x else x

private def high (z : G) := z.re.natAbs+z.im.natAbs

private def parse (f : Split.Raw) (J n : ℕ) : (Pack × List Piece) × ℕ :=
  let t : ℕ := 2^78
  let (k,n) := bits 2 n
  let (w,n) := bits 7 n
  let (u,n) := readG w n
  let (v,n) := readG w n
  let x := refineRoot f t k u
  let y := refineRoot f t k v
  let z := quot (-f.b*(t:G)) f.a-x-y
  let h₁ := high (f.b*(t:G)+f.a*(x+y+z))
  let h₂ := high (f.d*(t:G)^2-f.a*(x*y+x*z+y*z))
  let h₃ := high (f.e*(t:G)^3+f.a*x*y*z)
  let (xs,n) := steps J n
  let (ys,n) := steps J n
  let (zs,n) := steps J n
  let P : Pack := ⟨Rapid.sqrtFast (Rapid.fastN f.a),t,x,y,z,
    Rapid.sqrtFast (Rapid.fastN (x-y)),Rapid.sqrtFast (Rapid.fastN (x-z)),Rapid.sqrtFast (Rapid.fastN (y-z)),
    h₁,h₂,h₃,xs,ys,zs⟩
  let (gs,n) := many piece (boxes P).length n
  ((P,gs),n)

private def swap (W : Mat) (flag : ℕ) : Mat :=
  if flag=0 then W else ⟨W.d,W.e,W.a,W.b⟩

private theorem swap_mem {W : Mat} {p q : G} (hw : W.inL p q) (flag : ℕ) :
    (swap W flag).inL p q := by
  unfold swap
  split
  · exact hw
  obtain ⟨i,j,hp,hq⟩ := hw
  exact ⟨j,i,by rw [hp];simp only [Mat.x, add_comm],by rw [hq];simp only [Mat.y,add_comm]⟩

private def tiny (accept : G → G → Bool) (c : G) (f : Form) (W : Mat) : Bool :=
  let F := reduced c f W
  exactScale c f W F &&
    ((Rapid.limit c f (Rapid.e W.d) (Rapid.e W.e) (Rapid.det W) 0 || Rapid.limit c f (Rapid.e W.a) (Rapid.e W.b) (Rapid.det W) 0 ||
      decide (F.a=0 ∧ F.e=0)) && Rapid.grid accept c f W 1 1)

private def regular (accept : G → G → Bool) (c : G) (f : Form) (W : Mat)
    (I J : ℕ) (z : Pack × List Piece) : Bool :=
  let F := reduced c f W
  exactScale c f W F &&
    (Rapid.limit c f (Rapid.e W.d) (Rapid.e W.e) (Rapid.det W) (I^2) &&
    (Rapid.limit c f (Rapid.e W.a) (Rapid.e W.b) (Rapid.det W) (J^2) &&
    (checkPack F I J z.1 &&
    (Rapid.grid accept c f W 1 0 && allCuts accept c f W (boxes z.1) z.2))))

def run (accept : G → G → Bool) (c : G) (f : Form) (W : Mat) (n : ℕ) : Bool × ℕ :=
  let (tag,n) := bits 1 n
  if tag = 0 then (tiny accept c f W,n) else
    let (flag,n) := bits 1 n
    let W := swap W flag
    let (I,n) := bits 10 n
    let (J,n) := bits 10 n
    let (z,n) := parse (reduced c f W) J n
    (regular accept c f W I J z,n)

private theorem tiny_ok {c x : G} {f : Form} {p q : G} (h : Data c x f p q)
    {W : Mat} (hw : W.inL p q) {accept : G → G → Bool}
    (ht : tiny accept c f W=true) : accept c x=true := by
  obtain ⟨i,j,hp,hq⟩ := hw
  simp only [tiny,Rapid.limit_eq,Rapid.grid_eq,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ht
  obtain ⟨hs,hcases,hg⟩ := ht
  have he := scale_ok h hs hp hq
  have hm : N i ≤ 1 ∧ N j ≤ 1 := by
    rcases hcases with (hi|hj)|ha
    · have hi' := first h hp hq hi
      exact ⟨hi'.trans (by decide),unit_i (prim he).symm hi'⟩
    · have hj' := second h hp hq hj
      exact ⟨unit_i (prim he) hj',hj'.trans (by decide)⟩
    · exact axes he ha
  exact Grid.test_sound h hp hq hm.1 hm.2 hg

private theorem regular_ok {c x : G} {f : Form} {p q : G} (h : Data c x f p q)
    {W : Mat} (hw : W.inL p q) {accept : G → G → Bool}
    {I J : ℕ} {z : Pack × List Piece} (ht : regular accept c f W I J z=true) :
    accept c x=true := by
  obtain ⟨i,j,hp,hq⟩ := hw
  simp only [regular,Rapid.limit_eq,Rapid.grid_eq,Bool.and_eq_true] at ht
  obtain ⟨hs,hi,hj,hk,h0,hs'⟩ := ht
  have he := scale_ok h hs hp hq
  by_cases hz : j=0
  · have hzero : N j ≤ 0 := by rw [hz];decide
    exact Grid.test_sound h hp hq (unit_i (prim he) hzero) hzero h0
  obtain ⟨u,hu,hu'⟩ := cover_all he (first h hp hq hi) (second h hp hq hj) hz hk
  exact cuts_sound h hp hq (prim he) hu' hu hs'

theorem sound {c x : G} {f : Form} {p q : G} (h : Data c x f p q)
    {W : Mat} (hw : W.inL p q) {accept : G → G → Bool} {n : ℕ}
    (ht : (run accept c f W n).1=true) : accept c x=true := by
  unfold run at ht
  dsimp only at ht
  split at ht
  · exact tiny_ok h hw ht
  · exact regular_ok h (swap_mem hw _) ht

end GKlein.Cub.Narrow
