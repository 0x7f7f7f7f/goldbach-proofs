import Conjectures.Erdos.P1020.Compute

-- SPDX-License-Identifier: Apache-2.0
noncomputable section
namespace Checker.Wire
def unpack {A : Type} (q : Nat) (step : Nat → A → A) (l : List Nat) (y : A) : A :=
  List.rec (motive := fun _ => A) y (fun c _ endv =>
    let f := Nat.rec (motive := fun _ => Nat → A) (fun _ => endv)
      (fun _ prev v => force (Nat.mod v (Nat.pow 2 q)) fun m =>
        step m (force (Nat.shiftRight v q) prev))
      (Nat.mod c 256)
    force (Nat.shiftRight c 8) f) l

def branch (q : Nat) (p : Path) : Path :=
  sel (Nat.blt q 2) (sel (Nat.beq q 0) (.w p) (.x p)) (sel (Nat.beq q 2) (.y p) (.z p))

def path : Nat → Path :=
  Nat.rec (motive := fun _ => Nat → Path) (fun _ => .e)
    (fun _ go k => sel (Nat.ble k 1) .e (branch (Nat.mod k 4) (force (Nat.shiftRight k 2) go))) 10

def abr (code : Nat) (s : List Shape) : List Shape :=
  sel (Nat.beq code 0) (Shape.nil :: s) (sel (Nat.beq code 1) (Shape.leaf :: s)
    (match s with
     | a :: b :: c :: d :: t => Shape.node a b c d :: t
     | _ => []))
def sh (l : List Nat) : Shape := (unpack 2 abr l []).headD Shape.nil

/- The system data name registers by index. The four starting branches hold
64, 256, 512 + 2048 and 4096 locations at varying depths. -/
def reg (r : Nat) : Path :=
  force (sel (Nat.blt r 64) (Nat.add 256 (Nat.mul 4 r))
    (sel (Nat.blt r 320) (Nat.add 769 (Nat.mul 4 r))
    (sel (Nat.blt r 832) (Nat.add 1538 (Nat.mul 8 r))
    (sel (Nat.blt r 4928) (Nat.add 13059 (Nat.mul 4 r))
      (Nat.add 16390 (Nat.mul 8 (Nat.sub r 4928))))))) path

abbrev Job := List (Path × Ex)
abbrev CPU := List Ex × Job

def localStep (kind val pool : Nat) (q : CPU) : CPU :=
  Prod.rec (motive := fun _ => CPU) (fun l p =>
    sel (Nat.blt kind 4)
      (List.rec (motive := fun _ => CPU) ([],p) (fun a t _ =>
        sel (Nat.blt kind 2)
          (List.rec (motive := fun _ => CPU) ([],p) (fun b u _ =>
            (sel (Nat.beq kind 0) (Ex.add a b) (Ex.mul a b) :: u,p)) t)
          (sel (Nat.beq kind 2) (Ex.smul true 1 a :: t,p) (Ex.inv a :: t,p))) l)
      (sel (Nat.blt kind 6) (Ex.ref (reg val) :: l,p)
      (sel (Nat.beq kind 6)
        (List.rec (motive := fun _ => CPU) ([],p) (fun a t _ => (t,(reg val,a)::p)) l)
        (force (Nat.shiftRight pool (Nat.mul val 30)) fun v =>
          let g := Nat.beq (Nat.mod v 2) 1
          let k := Nat.mod (Nat.shiftRight v 1) 32768
          force (Nat.mod (Nat.shiftRight v 16) 16384) fun d =>
            sel (Nat.beq d 0)
              (List.rec (motive := fun _ => CPU) ([],p) (fun a t _ => (Ex.smul g k a::t,p)) l)
              (Ex.const g k d::l,p))))) q

def runCode (pool : Nat) (l : List Nat) : Job :=
  (List.rec (motive := fun _ => CPU) ([],[]) (fun c _ tailv =>
    let f := Nat.rec (motive := fun _ => Nat → CPU) (fun _ => tailv)
      (fun _ next v =>
        force (Nat.mod v 8) fun kind =>
        force (Nat.shiftRight v 3) fun data =>
        force (sel (Nat.blt kind 4) 0
          (sel (Nat.beq kind 4) 8 (sel (Nat.beq kind 7) 7 13))) fun n =>
        force (Nat.mod data (Nat.pow 2 n)) fun val =>
          localStep kind val pool (force (Nat.shiftRight data n) next))
      (Nat.mod c 256)
    force (Nat.shiftRight c 8) f) l).2

abbrev Group := List (Path × List Path)
abbrev Memory := List Path × Group × List Mon × List Nat

def collect (op : Nat) (q : Memory) : Memory :=
  match q with
  | (l,g,m,d) =>
    sel (Nat.blt op 4096)
      (path (Nat.add op 4096)::l,g,m,d)
      (sel (Nat.beq op 8191)
        (List.rec (motive := fun _ => Memory) ([],[],m,d)
          (fun h t _ => ([],[],⟨h,g⟩::m,t)) d)
        ([],(reg (Nat.sub op 4096),l)::g,m,d))

def allTerms (l bounds : List Nat) : Memory :=
  unpack 13 collect l ([],[],[],unpack 23 List.cons bounds [])

end Checker.Wire
end
