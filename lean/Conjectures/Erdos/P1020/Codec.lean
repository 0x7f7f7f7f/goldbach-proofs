import Conjectures.Erdos.P1020.Compute

/- SPDX-License-Identifier: Apache-2.0
Adapted from Rasmus Hjulskov, erdos-1020-lean. Packed polynomial checker. -/
noncomputable section

namespace Checker.Wire

/- Each word in a certificate records a shift, an index into a finite list of bit widths,
and biased mantissas. To spread them into the positions of the common layout, multiply by
a sum of powers of two and mask each copy at the desired location. Reduction modulo
2 ^ B - 1 folds the disjoint pieces into one word. A small offset in each digit, determined
by the residue of the word, avoids long zero runs. The checker tests the final integers. -/
structure Plan where
  len : Nat
  mult : Nat
  mask : Nat
  mid : Nat

def layout (l : List Nat) (B : Nat) : Nat → Plan :=
  List.rec (motive := fun _ => Nat → Plan) (fun _ => ⟨0, 0, 0, 0⟩)
    (fun d _ next v =>
      force (Nat.mod v 64) fun q =>
      force (Nat.shiftRight v 6) fun k =>
      Plan.rec (motive := fun _ => Plan) (fun n u m b =>
        sel (Nat.beq q 0)
          ⟨n, Nat.shiftLeft u d, Nat.shiftLeft m d, Nat.shiftLeft b d⟩
          ⟨Nat.add n q,
           Nat.succ (Nat.shiftLeft u (Nat.sub (Nat.add B d) q)),
           Nat.add (Nat.sub (Nat.pow 2 q) 1) (Nat.shiftLeft m (Nat.add B d)),
           Nat.add (Nat.pow 2 (Nat.sub q 1)) (Nat.shiftLeft b d)⟩)
        (next k)) l

def unpackWords (l : List Nat) (B bias scale step tags dic width : Nat) (chunks : List Nat) : List Nat :=
  let z := Nat.mul l.length 6
  let m := Nat.sub (Nat.pow 2 B) 1
  let head := Nat.add width 5
  List.rec (motive := fun _ => List Nat) [] (fun c _ tailv =>
    let f := Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => tailv)
      (fun _ next v =>
        force (Nat.mod v 32) fun i =>
        force (Nat.mod (Nat.shiftRight v 5) (Nat.pow 2 width)) fun j =>
        force (Nat.mod (Nat.shiftRight dic (Nat.mul j z)) (Nat.pow 2 z)) fun key =>
        Plan.rec (motive := fun _ => List Nat) (fun n u mask b =>
          force (Nat.shiftRight v head) fun w =>
          let a := Nat.mod (Nat.land (Nat.mul (Nat.mod w (Nat.pow 2 n)) u) mask) m
          let shift := Nat.add i scale
          force (Nat.sub (Nat.add bias (Nat.shiftLeft a shift)) (Nat.shiftLeft b shift)) fun x =>
          force (Nat.sub (Nat.add x (Nat.mul tags (Nat.mod x step)))
            (Nat.mul tags (Nat.shiftRight step 1))) fun out =>
            out :: (force (Nat.shiftRight w n) next))
          (layout l B key))
      (Nat.mod c 256)
    force (Nat.shiftRight c 8) f) chunks

def splitVec (n : Nat) (l : List Nat) : List Nat × List Nat :=
  Nat.rec (motive := fun _ => List Nat → List Nat → List Nat × List Nat)
    (fun m acc => (acc, m))
    (fun _ f m acc =>
      List.rec (motive := fun _ => List Nat × List Nat) (acc, [])
        (fun x t _ => f t (x :: acc)) m) n l []

def splitRows (n k : Nat) (l : List Nat) : List (List Nat) × List Nat :=
  Nat.rec (motive := fun _ => List Nat → List (List Nat) → List (List Nat) × List Nat)
    (fun m acc => (acc, m))
    (fun _ next m acc =>
      Prod.rec (motive := fun _ => List (List Nat) × List Nat)
        (fun a b => next b (a :: acc)) (splitVec k m)) n l []

def groups (shapes : Nat) (nums : List Nat) : List (List (List Nat)) :=
  Nat.rec (motive := fun _ => Nat → List Nat → List (List (List Nat)) → List (List (List Nat)))
    (fun _ _ acc => acc)
    (fun _ next v l acc =>
      Prod.rec (motive := fun _ => List (List (List Nat)))
        (fun a b => force (Nat.shiftRight v 10) fun w => next w b (a :: acc))
        (splitRows (Nat.mod v 32) (Nat.mod (Nat.shiftRight v 5) 32) l))
    (Nat.mod shapes 256) (Nat.shiftRight shapes 8) nums []

def readData (shapes B bias scale step tags dic width : Nat) (bs : List (List Nat)) (chunks : List Nat) :
    List (List (List Nat)) :=
  groups shapes (unpackWords bs.flatten B bias scale step tags dic width chunks)

end Checker.Wire
end
