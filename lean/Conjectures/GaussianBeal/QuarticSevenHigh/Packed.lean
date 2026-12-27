import Conjectures.GaussianBeal.QuarticSevenHigh.Check

namespace GQ7H.Packed

-- The decoder only supplies witnesses. All algebraic conditions, bounds and
-- coverage of the computed candidates are checked by Dispatch.accept.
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

private def inverse (n : ℕ) : G × ℕ :=
  let (tag,n) := bits 1 n
  if tag = 0 then (0,n) else
    let (x,n) := bits 10 n
    let (y,n) := bits 10 n
    (⟨(x:ℤ)-512,(y:ℤ)-512⟩,n)

private def answer (g n : ℕ) : ((Ray × G) × Dispatch.Answer) × ℕ :=
  let (flag,n) := bits 1 n
  let ((u,x,y),n) := if flag = 0 then (((0:G),(0:G),(0:G)),n) else
      let (u,n) := getG n
      let (x,n) := getG n
      let (y,n) := getG n
      ((u,x,y),n)
  let (h,n) := inverse n
  let (r,n) := getG n
  let (s,n) := getG n
  let (big,n) := bits 1 n
  let (j,n) := if big = 0 then (0,n) else bits 24 n
  let a : Dispatch.Answer := if flag = 0 then .direct g j r s else .lift g j u x y
  (((⟨r,s⟩,h),a),n)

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
    let (ls,n) := many (answer 3) count n
    (.live (.triple (ls.map Prod.fst)) (ls.map Prod.snd),n)
  else
    let (((w,h),z),n) := answer 1 n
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

end GQ7H.Packed
