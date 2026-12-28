import Mathlib.Data.Nat.Basic
/- SPDX-License-Identifier: Apache-2.0
Adapted from Rasmus Hjulskov, erdos-1020-lean. Packed polynomial checker. -/

section



noncomputable section

namespace Checker


def force {α : Type} (n : Nat) (f : Nat → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun k _ => f k) (Nat.succ n)


def sel {α : Type} (b : Bool) (x y : α) : α := Bool.rec (motive := fun _ => α) y x b


def flip (g h : Bool) : Bool :=
  Bool.rec (motive := fun _ => Bool) h (Bool.rec (motive := fun _ => Bool) true false h) g


def signed {α : Type} (g h : Bool) (x y : Nat) (k : Bool → Nat → α) : α :=
  Bool.rec (motive := fun _ => α) (k g (Nat.add x y))
    (Bool.rec (motive := fun _ => α) (k h (Nat.sub y x)) (k g (Nat.sub x y)) (Nat.ble y x)) (flip g h)


structure TM where
  g : Bool
  X : Nat
  M : Nat
  e : Nat

namespace TM

def zero : TM := ⟨false, 0, 0, 0⟩


def on {α : Type} (p : TM) (f : Bool → Nat → Nat → Nat → α) : α :=
  TM.rec (motive := fun _ => α) f p

def add (p q : TM) : TM :=
  p.on fun g X M e => q.on fun g' X' M' e' =>
    signed g g' X X' fun g X => ⟨g, X, Nat.add M M', Nat.add e e'⟩

def smul (g : Bool) (k : Nat) (p : TM) : TM :=
  p.on fun g' X M e => ⟨flip g g', Nat.mul k X, Nat.mul k M, Nat.mul k e⟩


def force {α : Type} (p : TM) (f : TM → α) : α :=
  p.on fun g X M e => Checker.force M fun M => Checker.force e fun e =>
    sel g (f ⟨true, X, M, e⟩) (f ⟨false, X, M, e⟩)

end TM


def ones (w D n₁ n₂ : Nat) : Nat :=
  Nat.mul (Nat.div (Nat.sub (Nat.pow 2 (Nat.mul w n₁)) 1) (Nat.sub (Nat.pow 2 w) 1))
    (Nat.div (Nat.sub (Nat.pow 2 (Nat.mul (Nat.mul w D) n₂)) 1)
      (Nat.sub (Nat.pow 2 (Nat.mul w D)) 1))


def ds (w x : Nat) : Nat := Nat.mod x (Nat.sub (Nat.pow 2 w) 1)


def positive (w o U : Nat) : Nat :=
  Nat.land U (Nat.mul (Nat.land (Nat.shiftRight U (Nat.sub w 1)) o)
    (Nat.sub (Nat.pow 2 (Nat.sub w 1)) 1))


def shiftBy (B : Nat) (g : Bool) (X : Nat) : Nat := sel g (Nat.sub B X) (Nat.add B X)


def absSum (w H : Nat) (g : Bool) (X : Nat) : Nat :=
  ds w (Nat.add (Nat.mul 2 (ds w H))
    (sel g (ds w X) (Nat.sub (Nat.sub (Nat.pow 2 w) 1) (ds w X))))


def size (w o : Nat) (g : Bool) (X : Nat) : Nat :=
  absSum w (positive w o (shiftBy (Nat.shiftLeft o (Nat.sub w 1)) g X)) g X


structure Par where
  w : Nat
  s : Nat
  a : Nat
  b : Nat
  D : Nat

namespace Par

variable (P : Par)

def ok : Bool :=
  Nat.ble 1 P.s && (Nat.blt P.s P.w && Nat.blt (Nat.mul 4 P.a) P.D)

def keep : Nat := ones P.w P.D (Nat.succ (Nat.mul 2 P.a)) (Nat.succ (Nat.mul 2 P.b))
def full : Nat := ones P.w 1 1 (Nat.mul P.D (Nat.succ (Nat.mul 4 P.b)))

def mid : Nat := Nat.mul P.w (Nat.add P.a (Nat.mul P.D P.b))
def count : Nat := Nat.mul (Nat.succ (Nat.mul 2 P.a)) (Nat.succ (Nat.mul 2 P.b))
def half : Nat := Nat.pow 2 (Nat.sub P.w 1)
def bias : Nat := Nat.shiftLeft P.full (Nat.sub P.w 1)
def keepAll : Nat := Nat.mul P.keep (Nat.sub (Nat.pow 2 P.w) 1)
def keepHigh : Nat := Nat.mul P.keep (Nat.sub (Nat.pow 2 (Nat.sub P.w P.s)) 1)
def keepBias : Nat := Nat.shiftLeft P.keep (Nat.sub (Nat.sub P.w 1) P.s)
def one : Nat := Nat.pow 2 P.s


def cut (K : Nat) (M e : Nat) : TM :=
  signed false true (Nat.land (Nat.shiftRight K P.s) P.keepHigh) P.keepBias fun g X => ⟨g, X, M, e⟩


def trim (g : Bool) (Z : Nat) (e : Nat) : TM :=
  (fun U => (fun H => (fun K =>
    force (absSum P.w H g Z) fun n =>
    force (ds P.w (Nat.add (Nat.mul 2 (ds P.w (Nat.land (Nat.shiftRight H P.mid) P.keepAll)))
      (Nat.add (Nat.mul P.count P.half)
        (Nat.sub (Nat.sub (Nat.pow 2 P.w) 1) (ds P.w K))))) fun k =>
    P.cut K (Nat.add (Nat.shiftRight k P.s) P.count)
      (Nat.add (Nat.shiftRight (Nat.add e (Nat.sub n k)) P.s) (Nat.succ P.count)))
    (Nat.land (Nat.shiftRight U P.mid) P.keepAll))
    (positive P.w P.full U))
    (shiftBy P.bias g Z)


def bad : TM := ⟨false, 0, Nat.pow 2 P.w, Nat.pow 2 P.w⟩

def mul (p q : TM) : TM :=
  p.on fun g X M e => q.on fun g' X' M' e' =>
    sel (Nat.blt (Nat.mul (Nat.succ M) (Nat.succ M')) P.half)
      (P.trim (flip g g') (Nat.mul X X') (Nat.add (Nat.mul e (Nat.add M' e')) (Nat.mul M e')))
      P.bad


def const (g : Bool) (n d : Nat) : TM :=
  force (Nat.div (Nat.mul n P.one) d) fun q => ⟨g, Nat.mul q (Nat.pow 2 P.mid), q, 1⟩


def err (n d : Nat) (p : TM) : TM :=
  ⟨p.g, p.X, p.M, Nat.add p.e (Nat.succ (Nat.div (Nat.mul n P.one) d))⟩


def var (k deg : Nat) : TM :=
  sel (Nat.ble 1 deg)
    ⟨false, Nat.mul (Nat.pow 2 (Nat.sub P.s 1))
      (Nat.add (Nat.pow 2 (Nat.add P.mid (Nat.mul P.w k))) (Nat.pow 2 (Nat.sub P.mid (Nat.mul P.w k)))),
      P.one, 0⟩
    P.bad


def norm (p : TM) : Nat :=
  sel (Nat.blt p.M P.half) (size P.w P.keep p.g p.X) p.M


def newton (p z : TM) : TM :=
  (P.mul z (TM.add (P.const false 2 1) (TM.smul true 1 (P.mul p z)))).force fun y =>
    ⟨y.g, y.X, y.M, 0⟩


def inv (p : TM) : TM :=
  (fun c => force (Nat.div (Nat.mul P.one P.one)
      (sel (Nat.ble P.half c) (Nat.sub c P.half) (Nat.sub P.half c))) fun q =>
    (fun z => (fun r => force (Nat.add (P.norm r) r.e) fun d =>
      sel (Nat.blt d P.one)
        ⟨z.g, z.X, z.M, Nat.succ (Nat.div (Nat.mul z.M d) (Nat.sub P.one d))⟩
        P.bad) (TM.add (P.const false 1 1) (TM.smul true 1 (P.mul p z))))
    (P.newton p (P.newton p (P.newton p (P.newton p (P.newton p
      ⟨sel (Nat.ble P.half c) false true, Nat.mul q (Nat.pow 2 P.mid), q, 0⟩))))))
  (Nat.mod (Nat.shiftRight (shiftBy (Nat.shiftLeft P.keep (Nat.sub P.w 1)) p.g p.X) P.mid)
    (Nat.pow 2 P.w))

end Par

end Checker

end

section



noncomputable section

namespace Checker

structure Region where
  m₁ : Nat
  m₂ : Nat
  r₁ : Nat
  r₂ : Nat
  
  p : Nat
  q : Nat
  
  g : Nat × Nat
  C : Nat × Nat
  
  J : Nat


def Region.ok (R : Region) : Bool := Nat.ble 2 R.m₁ && Nat.ble 2 R.r₁

namespace Par

variable (P : Par)

def sub (p q : TM) : TM := TM.add p (TM.smul true 1 q)

def nat (n : Nat) : TM := P.const false n 1


def coord (v : TM) (a b : Nat) : TM :=
  bif Nat.beq a b then P.const false 1 a
  else bif Nat.beq b 0 then
    TM.add (P.const false 1 (Nat.mul 2 a)) (P.mul (P.const false 1 (Nat.mul 2 a)) v)
  else
    TM.add (P.const false (Nat.add a b) (Nat.mul 2 (Nat.mul a b)))
      (P.mul (P.const false (Nat.sub b a) (Nat.mul 2 (Nat.mul a b))) v)


def prod (f : Nat → TM) (n : Nat) : TM :=
  Nat.rec (motive := fun _ => TM) (P.nat 1) (fun i t => P.mul t (f i)) n


def massM (y : TM) (m : Nat) : TM :=
  P.mul (P.prod (fun i => sub (P.nat m) (TM.smul false i y)) m)
    (P.inv (P.prod (fun i => sub (P.nat (Nat.succ m)) (TM.smul false (Nat.succ i) y)) m))


def massR (x y : TM) (n : Nat) (k : TM → TM → TM × TM × TM) : TM × TM × TM :=
  let xy := P.mul x y
  let f := fun i => TM.add (sub (P.nat 1) y) (TM.smul false (Nat.succ i) xy)
  let g := fun i => TM.add (P.nat 1) (TM.smul false (Nat.succ i) xy)
  let xyy := P.mul xy y
  k (P.mul (P.prod f n) (P.inv (P.prod g n)))
    (Nat.rec (motive := fun _ => TM) (P.nat 0) (fun i a => TM.add a
      (P.mul (P.mul (TM.smul false (Nat.succ i) xyy) (P.inv (P.mul (f i) (sub (g i) x))))
        (TM.add (P.nat 1) (P.mul x a)))) n)



def pow (x : TM) (n : Nat) : TM := P.prod (fun _ => x) n


def binom (n k : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 1
    (fun i c => Nat.div (Nat.mul c (Nat.sub n i)) (Nat.succ i)) k


def tail (y : TM) (n : Nat) (l : List TM) : Nat → TM :=
  List.rec (motive := fun _ => Nat → TM) (fun _ => P.nat 0)
    (fun g _ f k => TM.add (TM.smul false (binom n (Nat.succ k)) (P.mul (P.pow y k) g)) (f (Nat.succ k))) l


def powers (y : TM) (n : Nat) : List TM :=
  Nat.rec (motive := fun _ => List TM) [P.nat 1]
    (fun j l => P.mul (P.const false 1 (Nat.succ (Nat.succ j)))
      (sub (P.nat 1) (P.tail y (Nat.succ (Nat.succ j)) l 1)) :: l) n

def last (l : List TM) : TM :=
  List.rec (motive := fun _ => TM) TM.bad (fun g _ _ => g) l
where TM.bad : TM := ⟨false, 0, 0, 0⟩


def geom (z : TM) (j : Nat) : TM :=
  Nat.rec (motive := fun _ => TM) (P.nat 0) (fun _ s => TM.add (P.nat 1) (P.mul z s)) j


def slope (v : TM) (j : Nat) : TM :=
  Nat.rec (motive := fun _ => TM) (P.nat 0) (fun _ s => P.mul (TM.add (P.nat 1) s) v) j


def coeff (y v : TM) (j : Nat) : TM :=
  P.mul (P.const (Nat.beq (Nat.mod j 2) 1) 1 (Nat.succ j))
    (P.mul (last (P.powers y (Nat.succ j))) (P.slope v (Nat.succ j)))

def sum (f : Nat → TM) (n : Nat) : TM :=
  Nat.rec (motive := fun _ => TM) (P.nat 0) (fun j s => TM.add s (f j)) n


def expo (k : Nat) (z : TM) : TM :=
  P.err 1 (Nat.pow 10 17) (Nat.rec (motive := fun _ => Nat → TM) (fun _ => P.nat 0)
    (fun _ f i => TM.add (P.const false 1 (fact (Nat.add i k))) (P.mul z (f (Nat.succ i)))) 20 0)
where fact (n : Nat) : Nat := Nat.rec (motive := fun _ => Nat) 1 (fun i f => Nat.mul (Nat.succ i) f) n


def logs (x y : TM) (m₁ r₁ J : Nat) (k : TM → TM → TM × TM × TM) : TM × TM × TM :=
  let v := P.inv (sub (P.nat 1) y)
  let u := P.mul x (P.inv (sub (P.nat 1) x))
  let a := P.coeff y v
  k (P.err 1 (Nat.pow m₁ (Nat.succ J))
      (P.err 2 (Nat.pow r₁ (Nat.succ J))
        (sub (P.sum (fun j => TM.add
          (P.mul (P.const false 1 (Nat.mul (Nat.succ j) (Nat.succ (Nat.succ j)))) (P.pow y (Nat.succ j)))
          (P.mul (a j) (P.pow x (Nat.succ j)))) J) (P.nat 1))))
    (P.err (Nat.succ J) (Nat.pow (Nat.sub m₁ 1) (Nat.succ J))
      (P.sum (fun j => P.mul (a j) (P.mul (P.pow u (Nat.succ j))
        (P.geom (sub (P.nat 1) x) (Nat.succ j)))) J))


def masses (R : Region) (x y : TM) : TM × TM × TM :=
  bif Nat.beq R.m₁ R.m₂ && Nat.ble 1 R.m₁ then
    let e := P.massM y R.m₁
    let f := P.massM y (Nat.sub R.m₁ 1)
    (e, f, TM.smul false R.m₁ (sub f e))
  else bif Nat.beq R.r₁ R.r₂ then
    P.massR x y (Nat.sub R.r₁ 1) fun e a =>
      let v := P.mul e a
      (e, TM.add e (P.mul x v), v)
  else P.logs x y R.m₁ R.r₁ R.J fun l d =>
      let e := P.expo 0 l
      let v := P.mul e (P.mul d (P.expo 1 (P.mul x d)))
      (e, TM.add e (P.mul x v), v)


def inputs (R : Region) : List TM :=
  let x := P.coord (P.var 1 P.a) R.m₁ R.m₂
  let y := P.coord (bif Nat.beq R.m₁ R.m₂ then P.var 1 P.a else P.var P.D P.b) R.r₁ R.r₂
  let t := P.masses R x y
  let u := sub (P.nat 1) (P.mul y t.2.1)
  let v := sub (P.nat 1) (P.mul y t.1)
  [x, y, t.1, t.2.1, P.mul (P.mul (sub (P.nat 1) y) t.2.2) (P.inv (P.mul u v)),
    P.const false R.g.1 R.g.2, P.const false R.C.1 R.C.2,
    bif Nat.beq R.q 0 then TM.smul false R.p y else P.const false R.p R.q]

end Par

end Checker

end

section



noncomputable section

namespace Checker



inductive Path | e | w (p : Path) | x (p : Path) | y (p : Path) | z (p : Path)

inductive Env (α : Type) | nil | leaf (t : α) | node (w x y z : Env α)

namespace Env

variable {α : Type}


def part (k : Env α → Env α → Env α → Env α → Env α) (E : Env α) : Env α :=
  Env.rec (motive := fun _ => Env α) .nil (fun _ => .nil) (fun w x y z _ _ _ _ => k w x y z) E


def val (z : α) (E : Env α) : α :=
  Env.rec (motive := fun _ => α) z (fun t => t) (fun _ _ _ _ _ _ _ _ => z) E

def get (z : α) (p : Path) : Env α → α :=
  Path.rec (motive := fun _ => Env α → α) (fun E => E.val z)
    (fun _ f E => f (E.part fun w _ _ _ => w)) (fun _ f E => f (E.part fun _ x _ _ => x))
    (fun _ f E => f (E.part fun _ _ y _ => y)) (fun _ f E => f (E.part fun _ _ _ z => z)) p


def split (E : Env α) (k : Env α → Env α → Env α → Env α → Env α) : Env α :=
  Env.rec (motive := fun _ => Env α) (k .nil .nil .nil .nil) (fun _ => k .nil .nil .nil .nil)
    (fun w x y z _ _ _ _ => k w x y z) E

def set (p : Path) (t : α) : Env α → Env α :=
  Path.rec (motive := fun _ => Env α → Env α) (fun _ => .leaf t)
    (fun _ f E => E.split fun w x y z => .node (f w) x y z)
    (fun _ f E => E.split fun w x y z => .node w (f x) y z)
    (fun _ f E => E.split fun w x y z => .node w x (f y) z)
    (fun _ f E => E.split fun w x y z => .node w x y (f z)) p

end Env



inductive Ex
  | ref (p : Path)
  
  | const (g : Bool) (n d : Nat)
  | add (a b : Ex)
  
  | smul (g : Bool) (k : Nat) (a : Ex)
  | mul (a b : Ex)
  | inv (a : Ex)

def Ex.eval (P : Par) (E : Env TM) (x : Ex) : TM :=
  Ex.rec (motive := fun _ => TM) (fun p => E.get TM.zero p) (fun g n d => P.const g n d)
    (fun _ _ => TM.add) (fun g k _ => TM.smul g k) (fun _ _ => P.mul) (fun _ => P.inv) x


def run (P : Par) (l : List (Path × Ex)) : Env TM → Env TM :=
  List.rec (motive := fun _ => Env TM → Env TM) (fun E => E)
    (fun d _ f E => (d.2.eval P E).force fun t => f (E.set d.1 t)) l


def store (l : List TM) : List Path → Env TM → Env TM :=
  List.rec (motive := fun _ => List Path → Env TM → Env TM) (fun _ E => E)
    (fun t _ f ps E => List.rec (motive := fun _ => Env TM) E
      (fun p ps _ => t.force fun t => f ps (E.set p t)) ps) l




abbrev Digits := List (Nat × List (Nat × Nat))


def cheb (v n k : Nat) : Nat :=
  Nat.add (Nat.pow 2 (Nat.mul v (Nat.sub n k))) (Nat.pow 2 (Nat.mul v (Nat.add n k)))


def inner {α : Type} (l : List (Nat × Nat)) : Nat → Nat → (Nat → Nat → α) → α :=
  List.rec (motive := fun _ => Nat → Nat → (Nat → Nat → α) → α) (fun x s k => k x s)
    (fun c _ f x s k => Prod.rec (motive := fun _ => α) (fun q z =>
      force (Nat.shiftRight x q) fun y =>
        force (Nat.add s (Nat.mul (Nat.mod x (Nat.pow 2 q)) z)) fun s => f y s k) c) l

def decode (l : Digits) : Nat → Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat → Nat) (fun _ s => s)
    (fun c _ f x s => inner c.2 x 0 fun y t => f y (Nat.add s (Nat.mul t c.1))) l


def middle (l : Digits) : Nat :=
  List.rec (motive := fun _ => Nat) 0
    (fun c _ s => Nat.add s (Nat.mul (List.rec (motive := fun _ => Nat) 0
      (fun d _ t => Nat.add t (Nat.mul (Nat.pow 2 (Nat.sub d.1 1)) d.2)) c.2) c.1)) l


def height (l : Digits) : Nat :=
  List.rec (motive := fun _ => Nat) 0
    (fun c _ s => Nat.add s (List.rec (motive := fun _ => Nat) 0
      (fun d _ t => Nat.add t (Nat.pow 2 (Nat.sub d.1 1))) c.2)) l


def mkRow (l : Digits) (m : Nat) (x : List Nat) : List (Bool × Nat) :=
  List.rec (motive := fun _ => List (Bool × Nat)) []
    (fun x _ r => (fun y => signed false true y m fun g X => (g, X) :: r) (decode l x 0)) x


def dot {α : Type} (l : List (Bool × Nat)) :
    List (Bool × Nat) → Bool → Nat → (Bool → Nat → α) → α :=
  List.rec (motive := fun _ => List (Bool × Nat) → Bool → Nat → (Bool → Nat → α) → α)
    (fun _ g X k => k g X)
    (fun x _ f m g X k => List.rec (motive := fun _ => α) (k g X)
      (fun y m' _ => Prod.rec (motive := fun _ => α) (fun g₁ X₁ =>
        Prod.rec (motive := fun _ => α) (fun g₂ X₂ =>
          signed g (flip g₁ g₂) X (Nat.mul X₁ X₂) fun g X => f m' g X k) y) x) m) l


def sharp (w o M : Nat) (g : Bool) (X : Nat) : TM :=
  ⟨g, X, sel (Nat.blt M (Nat.pow 2 (Nat.sub w 1))) (size w o g X) M, 0⟩


def rowSquares (w o M : Nat) (x : List (Bool × Nat)) (done : List (List (Bool × Nat)))
    (rest : List TM) : List TM :=
  List.rec (motive := fun _ => List TM) (dot x x false 0 (sharp w o M) :: rest)
    (fun y _ r => TM.smul false 2 (dot x y false 0 (sharp w o M)) :: r) done


def squares (w o h : Nat) (l : List (List (Bool × Nat))) (rest : List TM) :
    List (List (Bool × Nat)) → List TM :=
  List.rec (motive := fun _ => List (List (Bool × Nat)) → List TM) (fun _ => rest)
    (fun x _ f done => force (Nat.mul h x.length) fun M =>
      rowSquares w o M x done (f (done ++ [x]))) l


inductive Shape | nil | leaf | node (w x y z : Shape)

def Shape.fill {α : Type} (s : Shape) : List TM → (Env TM → List TM → α) → α :=
  Shape.rec (motive := fun _ => List TM → (Env TM → List TM → α) → α) (fun l k => k .nil l)
    (fun l k => List.rec (motive := fun _ => α) (k .nil [])
      (fun t l _ => t.force fun t => k (.leaf t) l) l)
    (fun _ _ _ _ f g h i l k => f l fun w l => g l fun x l => h l fun y l => i l fun z l =>
      k (.node w x y z) l) s




structure Mon where
  bound : Nat
  terms : List (Path × List Path)


def gather (Z : Env TM) (l : List Path) : TM :=
  List.rec (motive := fun _ => TM) TM.zero (fun p l s =>
    List.rec (motive := fun _ => TM) (Z.get TM.zero p) (fun _ _ _ => TM.add (Z.get TM.zero p) s) l) l


def sumUp {α : Type} (Z V : Env TM) (l : List (Path × List Path)) :
    Bool → Nat → Nat → Nat → (Bool → Nat → Nat → Nat → α) → α :=
  List.rec (motive := fun _ => Bool → Nat → Nat → Nat → (Bool → Nat → Nat → Nat → α) → α)
    (fun g X M e k => k g X M e)
    (fun c _ f g X M e k => (gather Z c.2).on fun g₁ X₁ M₁ _ => (V.get TM.zero c.1).on fun g₂ X₂ M₂ e₂ =>
      signed g (flip g₁ g₂) X (Nat.mul X₁ X₂) fun g X =>
        force (Nat.add M (Nat.mul M₁ M₂)) fun M => force (Nat.add e (Nat.mul M₁ e₂)) fun e =>
          f g X M e k) l


def total (w o : Nat) (g : Bool) (X M e : Nat) (k : Nat → Bool) : Bool :=
  sel (Nat.blt M (Nat.pow 2 (Nat.sub w 1))) (force (Nat.add (size w o g X) e) k) false

def rest (Z V : Env TM) (w o : Nat) (l : List Mon) : Nat → (Nat → Bool) → Bool :=
  List.rec (motive := fun _ => Nat → (Nat → Bool) → Bool) (fun n k => k n)
    (fun m _ f n k => sumUp Z V m.terms false 0 0 0 fun g X M e => total w o g X M e fun d =>
      force (Nat.add n (Nat.mul m.bound d)) fun n => f n k) l


def test (Z V : Env TM) (w o mid unit : Nat) (l : List Mon) (one : List (Path × List Path)) : Bool :=
  sumUp Z V one false 0 0 0 fun g X M e => total w o g X M e fun d =>
  force (Nat.mod (Nat.shiftRight (shiftBy (Nat.shiftLeft o (Nat.sub w 1)) g X) mid)
    (Nat.pow 2 w)) fun c =>
  rest Z V w o l 0 fun n =>
  Nat.blt (Nat.add (Nat.mul unit (Nat.add d (Nat.mul 2 c))) n) (Nat.mul unit (Nat.pow 2 w))

end Checker

end

section



noncomputable section

namespace Checker


structure Sys where
  
  sizes : List Nat
  
  ins : List Path
  shape : Shape
  prog : List (Path × Ex)
  one : List (Path × List Path)
  mons : List Mon
  
  unit : Nat

structure Cert where
  P : Par
  R : Region
  
  bits : List (List Nat)
  
  blocks : List (List (List Nat))

namespace Cert

variable (C : Cert)


def deg₁ : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun q _ n => Nat.max (Nat.sub q.length 1) n) C.bits
def deg₂ : Nat := Nat.sub C.bits.length 1

def digits : Digits :=
  (C.bits.zipIdx).map fun b => (cheb (Nat.mul C.P.w C.P.D) C.deg₂ b.2,
    b.1.zipIdx.map fun q => (q.1, cheb C.P.w C.deg₁ q.2))

def allSquares : List TM :=
  let l := C.digits
  let h := Nat.mul 16 (Nat.mul (height l) (height l))
  let o := ones C.P.w C.P.D (Nat.succ (Nat.mul 4 C.deg₁)) (Nat.succ (Nat.mul 4 C.deg₂))
  List.rec (motive := fun _ => List TM) []
    (fun b _ r => squares C.P.w o h (b.map (mkRow l (middle l))) r []) C.blocks


def values (S : Sys) : Env TM := run C.P S.prog (store (C.P.inputs C.R) S.ins .nil)

def ok : Bool :=
  C.P.ok && (C.R.ok && (Nat.blt (Nat.add (Nat.mul 4 C.deg₁) (Nat.mul 2 C.P.a)) C.P.D &&
    C.bits.all fun l => l.all fun q => Nat.ble 1 q))

def lengths (l : List (List (List Nat))) (sizes : List Nat) : Bool :=
  Nat.beq l.length sizes.length && (l.zip sizes).all fun t => Nat.beq t.1.length t.2

def check (S : Sys) : Bool :=
  C.ok && (lengths C.blocks S.sizes &&
  S.shape.fill C.allSquares fun Z _ =>
    test Z (C.values S) C.P.w
      (ones C.P.w C.P.D (Nat.succ (Nat.add (Nat.mul 4 C.deg₁) (Nat.mul 2 C.P.a)))
        (Nat.succ (Nat.add (Nat.mul 4 C.deg₂) (Nat.mul 2 C.P.b))))
      (Nat.mul C.P.w (Nat.add (Nat.add (Nat.mul 2 C.deg₁) C.P.a)
        (Nat.mul C.P.D (Nat.add (Nat.mul 2 C.deg₂) C.P.b))))
      S.unit S.mons S.one)

end Cert

end Checker

end
