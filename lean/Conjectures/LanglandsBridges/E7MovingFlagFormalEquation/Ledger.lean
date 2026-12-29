import Conjectures.LanglandsBridges.E7MovingFlagFormalEquation.Chart

noncomputable section
namespace EMF
namespace Word

abbrev Mon := ℤ × List ℕ
abbrev Atom := Bool × L × Mon

def grow (p : L × ℕ) (u : Atom) : List Atom :=
  let a := p.1
  let b := u.2.1
  let k := u.2.2.1
  let v := p.2 :: u.2.2.2
  if u.1 then
    if ip a b = 0 then [] else [(false, a, -(ip a b)*k, v)]
  else if b = -a then
    [(true, a, -k, v), (false, a, k, p.2 :: v)]
  else if D b b = 1 ∧ D (a+b) (a+b) = 1 then
    [(false, a+b, sign ℤ a b * k, v)]
  else []

def advance (s : List Atom) (p : L × ℕ) : List Atom := s ++ s.flatMap (grow p)

def tape : List Atom :=
  (chartWord (fun i => i.val) (fun i => i.val + 16)).foldl advance [(false, e 6, 1, [])]

def row (s : List Atom) (b : L) : List Mon :=
  s.filterMap (fun u => if u.1 = false ∧ u.2.1 = b then some u.2.2 else none)

def input {A : Type} [CommRing A] (x y : T → A) (i : ℕ) : A :=
  if h : i < 16 then x ⟨i,by omega⟩ else if h' : i < 33 then y ⟨i-16,by omega⟩ else 0

def val {A : Type} [CommRing A] (f : ℕ → A) (m : Mon) : A :=
  (m.1 : A) * (m.2.map f).prod

def readRow {A : Type} [CommRing A] (x y : T → A) (s : List Mon) : A :=
  (s.map (val (input x y))).sum

end Word
end EMF
