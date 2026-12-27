import Conjectures.GaussianBeal.QuarticSevenLow.Dispatch

namespace GQ7L.Packed

-- The decoder only supplies witnesses. All algebraic conditions, bounds and
-- coverage of the computed candidates are checked by Dispatch.accept.
private def quot (x t : G) : G :=
  let z := x * star t
  ⟨z.re / t.norm,z.im / t.norm⟩

private def bits (k n : ℕ) : ℕ × ℕ := (n % 2^k, n >>> k)

private def getG (n : ℕ) : G × ℕ :=
  let (tag,n) := bits 5 n
  let (w,n) := if tag = 30 then
      let (v,n) := bits 5 n
      (30+v,n)
    else if tag = 31 then
      let (v,n) := bits 7 n
      (62+v,n)
    else (tag,n)
  let (x,n) := bits (w+1) n
  let (y,n) := bits (w+1) n
  (⟨(x:ℤ)-↑(2^w:ℕ), (y:ℤ)-↑(2^w:ℕ)⟩, n)

private def many {α : Type} (read : ℕ → α × ℕ) : ℕ → ℕ → List α × ℕ
  | 0,n => ([],n)
  | i+1,n =>
    let (v,n) := read n
    let (vs,n) := many read i n
    (v::vs,n)

private def dirs (D : G) (n : ℕ) : (G × G × G) × ℕ :=
  let (tag,n) := bits 2 n
  if tag = 0 then ((1,D,1),n)
  else if tag = 1 then
    let (r,n) := getG n
    ((r,1,0),n)
  else if tag = 2 then
    let (s,n) := getG n
    ((1,s,1),n)
  else
    let (s,n) := getG n
    let (r,n) := getG n
    let (u,n) := getG n
    ((r,s,u),n)

private def steps (target n : ℕ) : List ℕ × ℕ :=
  let (k,n) := bits 4 n
  let (xs,n) := many (bits 18) k n
  (xs ++ [target],n)

private def low (v : G) : ℕ := max v.re.natAbs v.im.natAbs
private def high (v : G) : ℕ := v.re.natAbs + v.im.natAbs

private def windows (c : G) (f : Form) (n : ℕ) : Windows.Cert × ℕ :=
  let (a,n) := bits 4 n
  let (b,n) := bits 5 n
  let (d,n) := bits 10 n
  let (e,n) := bits 16 n
  let (r,n) := bits 8 n
  let l := N c
  let radius := if 625 ≤ l then 72000 else 160000
  let m : Windows.Major := ⟨a,b,d,e,r,radius⟩
  let (lo,n) := bits 10 n
  let (x,n) := getG n
  let (y,n) := getG n
  let (i,n) := steps radius n
  let (j,n) := steps radius n
  let (k,n) := steps radius n
  let t : ℕ := 2^78
  let z := quot (-3*f.b*(t:G)) f.a - x - y
  let h₁ := high (3*f.b*(t:G)+f.a*(x+y+z))
  let h₂ := high (3*f.d*(t:G)^2-f.a*(x*y+x*z+y*z))
  let h₃ := high (f.e*(t:G)^3+f.a*x*y*z)
  let w : Windows.Pack :=
    ⟨lo,Nat.sqrt (N (c^3))+1,t,x,y,z,low (x-y),low (x-z),low (y-z),h₁,h₂,h₃,
      i,j,k⟩
  (⟨m,some w⟩,n)

private def grid (D u v : G) (g n : ℕ) : Grid.Cert × ℕ :=
  let (a,n) := getG n
  let (b,n) := getG n
  let (w,n) := getG n
  let d := if a = 0 then quot (-D) b else w
  let e := if a = 0 then w else quot (D+d*b) a
  let (flag,n) := bits 1 n
  let (j,n) := if flag = 0 then (0,n) else bits 8 n
  let (i,n) := if flag = 0 then (1,n) else bits 8 n
  (⟨a,b,d,e,u*a+v*b,u*d+v*e,g,i,j⟩,n)

private def inverse (n : ℕ) : G × ℕ :=
  let (tag,n) := bits 1 n
  if tag = 0 then (0,n) else
    let (x,n) := bits 10 n
    let (y,n) := bits 10 n
    (⟨(x:ℤ)-512,(y:ℤ)-512⟩,n)

private def answer (c : G) (f : Form) (D : G) (g n : ℕ) :
    ((Ray × G) × Dispatch.Answer) × ℕ :=
  let ((r,s,u),n) := dirs D n
  let v := quot (1-u*r) s
  let (h,n) := inverse n
  let (z,n) := windows c f n
  let (gs,n) := many (grid D u v g) (Windows.boxes z).length n
  (((⟨r,s⟩,h),.regular z gs),n)

private def common (n : ℕ) : G × ℕ :=
  let (x,n) := bits 3 n
  match x with
  | 0 => (⟨1,1⟩,n)
  | 1 => (⟨1,2⟩,n)
  | 2 => (⟨2,1⟩,n)
  | 3 => (⟨3,0⟩,n)
  | 4 => (⟨2,3⟩,n)
  | 5 => (⟨3,2⟩,n)
  | 6 => (⟨1,4⟩,n)
  | _ =>
    let (r,n) := bits 9 n
    let (s,n) := bits 9 n
    (⟨r,s⟩,n)

private def token (c : G) (f : Form) (n : ℕ) : Dispatch.Token × ℕ :=
  let (tag,n) := bits 2 n
  if tag = 0 then (.small 0 0,n)
  else if tag = 1 then
    let (k,n) := bits 12 n
    let (v,n) := bits 4 n
    let (r,n) := if v = 9 then getG n else
        ((⟨((v/3 : ℕ):ℤ)-1,((v % 3 : ℕ):ℤ)-1⟩ : G),n)
    (.small r k,n)
  else if tag = 2 then
    let (d,n) := common n
    (.live (.dead d) [],n)
  else if (3:ℤ) ∣ c.re ∧ (3:ℤ) ∣ c.im then
    let (count,n) := bits 2 n
    let D := quot (c^3) 3
    let (ls,n) := many (answer c f D 3) count n
    (.live (.triple (ls.map Prod.fst)) (ls.map Prod.snd),n)
  else
    let (((w,h),z),n) := answer c f (c^3) 1 n
    (.live (.single w h) [z],n)

def check : List (G × Form) → ℕ → Bool
  | [],_ => true
  | (c,f)::cs,n =>
    let t := token c f n
    Dispatch.accept c f t.1 && check cs t.2

theorem sound (c : G) (f : Form) (p q : G) (hit : Hit c f p q)
    (cs : List (G × Form)) (hm : (c,f) ∈ cs) (n : ℕ) (ht : check cs n = true) :
    False := by
  induction cs generalizing n with
  | nil => simp at hm
  | cons a cs ih =>
    rcases a with ⟨a,b⟩
    simp only [check, Bool.and_eq_true] at ht
    rcases List.mem_cons.mp hm with he | htail
    · have hfst := congrArg Prod.fst he
      have hsnd := congrArg Prod.snd he
      change c = a at hfst
      change f = b at hsnd
      subst a
      subst b
      exact Dispatch.sound c f p q hit _ ht.1
    · exact ih htail _ ht.2

end GQ7L.Packed
