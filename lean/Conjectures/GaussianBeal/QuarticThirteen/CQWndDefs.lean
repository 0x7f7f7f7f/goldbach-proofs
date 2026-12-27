import Conjectures.GaussianBeal.QuarticThirteen.CQBoxes

namespace QuarticOdd.Windows

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
structure Major where
  a : ℕ
  b : ℕ
  d : ℕ
  e : ℕ
  r : ℕ

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
structure Pack where
  lo : ℕ
  k : ℕ
  t : ℕ
  x : G
  y : G
  z : G
  xy : ℕ
  xz : ℕ
  yz : ℕ
  e₁ : ℕ
  e₂ : ℕ
  e₃ : ℕ
  xs : List ℕ
  ys : List ℕ
  zs : List ℕ

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
structure Cert where
  m : Major
  pack : Option Pack

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def majorOK (f : Form) (m : Major) : Bool := decide
  (0 < m.r ∧ m.a^2 ≤ N f.a ∧ N f.b ≤ m.b^2 ∧ N f.d ≤ m.d^2 ∧ N f.e ≤ m.e^2 ∧
    1 + 3*m.b*m.r^2 + 3*m.d*m.r + m.e ≤ m.a*m.r^3)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def broad (m : Major) (y : ℕ) : Box := ⟨0,1,y,m.r*y,1⟩

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def err₁ (f : Form) (z : Pack) : G :=
  3*f.b*(z.t:G)+f.a*(z.x+z.y+z.z)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def err₂ (f : Form) (z : Pack) : G :=
  3*f.d*(z.t:G)^2-f.a*(z.x*z.y+z.x*z.z+z.y*z.z)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def err₃ (f : Form) (z : Pack) : G :=
  f.e*(z.t:G)^3+f.a*z.x*z.y*z.z

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def width (z : Pack) : ℕ := 4*(z.k+1)*z.t^2

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def strips (z : Pack) (r : G) (b : ℕ) : ℕ → List ℕ → List Box
  | _, [] => []
  | l, y :: ys => ⟨r,z.t,y,width z,b*l^2⟩ :: strips z r b y ys

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def reaches : ℕ → List ℕ → Bool
  | l, [] => decide (160000 ≤ l)
  | _, y :: ys => reaches y ys

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def cuts (m : Major) (z : Pack) : List Box :=
  strips z z.x (m.a*z.xy*z.xz) z.lo z.xs ++
  (strips z z.y (m.a*z.xy*z.yz) z.lo z.ys ++
   strips z z.z (m.a*z.xz*z.yz) z.lo z.zs)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def boxes (z : Cert) : List Box :=
  match z.pack with
  | none => [broad z.m 160000]
  | some w => broad z.m w.lo :: cuts z.m w

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def errorOK (f : Form) (m : Major) (z : Pack) : Bool := decide
  (N (err₁ f z) ≤ z.e₁^2 ∧ N (err₂ f z) ≤ z.e₂^2 ∧ N (err₃ f z) ≤ z.e₃^2 ∧
   (z.e₁*m.r^2*z.t^2 + z.e₂*m.r*z.t + z.e₃)*160000^3 ≤ z.t^3)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def checkPack (c : G) (f : Form) (m : Major) (z : Pack) : Bool :=
  decide (N (c^6) ≤ (z.lo^3)^2 ∧ N (c^6) ≤ z.k^2 ∧
     z.xy^2 ≤ N (z.x-z.y) ∧ z.xz^2 ≤ N (z.x-z.z) ∧ z.yz^2 ≤ N (z.y-z.z)) &&
  (errorOK f m z && (reaches z.lo z.xs && (reaches z.lo z.ys && reaches z.lo z.zs)))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def sizes (w : Box) : Bool := decide (0 < w.t ∧ 0 < w.d)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def check (c : G) (f : Form) (z : Cert) : Bool :=
  majorOK f z.m &&
    ((decide (N (c^6) ≤ ((160000:ℕ)^3)^2) && (boxes z).all sizes) &&
    (match z.pack with
     | none => true
     | some w => checkPack c f z.m w))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem positive (c : G) (f : Form) (z : Cert) (hz : check c f z = true)
    (w : Box) (hw : w ∈ boxes z) : 0 < w.t ∧ 0 < w.d := by
  simp only [check, Bool.and_eq_true, List.all_eq_true] at hz
  exact of_decide_eq_true (hz.2.1.2 w hw)

end QuarticOdd.Windows
