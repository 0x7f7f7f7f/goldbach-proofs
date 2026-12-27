namespace Quint

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def spanB (f : Nat → Bool) (start : Nat) : Nat → Bool
  | 0 => true
  | n+1 => f (start+n) && spanB f start n

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem readSpan {f : Nat → Bool} {l n i : Nat}
    (h : spanB f l n = true) (hl : l ≤ i) (hu : i < l+n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [spanB,Bool.and_eq_true] at h
    by_cases he : i = l+n
    · exact he.symm ▸ h.1
    · exact ih h.2 (by omega)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def fifthList (p : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => fifthList p k ||| (1 <<< (192*(k^5 % p)))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem fifthBit {i p n : Nat} (hi : i < n) :
    (fifthList p n).testBit (192*(i^5 % p)) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [fifthList,Nat.testBit_or,Bool.or_eq_true]
    by_cases h : i = n
    · right
      rw [h,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow]
      simp
    · exact Or.inl (ih (by omega))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
structure Small where
  idx : Nat
  x : Nat
  y : Nat
  m : Nat

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
structure Gate where
  p : Nat
  e : Nat
  tab : Nat

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def leftVal (b : Small) (p e : Nat) := ((b.x+e*b.y) % p)^b.m % p

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def verify (g : Gate) (b : Small) : Bool :=
  let u := leftVal b g.p g.e
  let k := fifthList g.p g.p
  let t := (g.tab >>> b.idx) ||| (if u = 0 then 1 else 0)
  let v := (t ||| (t <<< (192*g.p))) >>> (192*u)
  v &&& k == k

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def valid (bs : List Small) (g : Gate) :=
  decide (1 < g.p) && ((g.e*g.e+1) % g.p == 0) && (bs.all (verify g) && decide (g.tab < 2^(192*g.p)))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def Pass (b : Small) (x y n : Nat) : Prop :=
  ∀ p e : Nat, 1 < p → (e*e+1) % p = 0 →
    ∃ z : Nat, z < p ∧
      (leftVal b p e + z^5 % p) % p = ((x+e*y+(p-(1+e)*70 % p)) % p)^n % p ∧
      (leftVal b p e ≠ 0 ∨ ((x+e*y+(p-(1+e)*70 % p)) % p)^n % p ≠ 0)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def fetch (g : Gate) (x y n : Nat) :=
  g.tab >>> (192*(((x+g.e*y+(g.p-(1+g.e)*70 % g.p)) % g.p)^n % g.p))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem readGate {g : Gate} {bs : List Small} {b : Small} {x y n : Nat}
    (h : valid bs g = true) (mem : b ∈ bs) (ok : Pass b x y n) :
    (fetch g x y n).testBit b.idx = true := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true] at h
  obtain ⟨⟨hp,he⟩,hv,htop⟩ := h
  obtain ⟨z,hz,eq,ne⟩ := ok g.p g.e hp he
  specialize hv b mem
  let u := leftVal b g.p g.e
  let t := (g.tab >>> b.idx) ||| (if u = 0 then 1 else 0)
  let k := fifthList g.p g.p
  let r := z^5 % g.p
  have ht : ((t ||| (t <<< (192*g.p))) >>> (192*u)) &&& k = k := beq_iff_eq.mp hv
  have hc : k.testBit (192*r) = true := fifthBit hz
  have H := congrArg (fun w : Nat => w.testBit (192*r)) ht
  rw [Nat.testBit_and,hc,Bool.and_true,Nat.testBit_shiftRight,Nat.testBit_or,
    Nat.testBit_shiftLeft] at H
  have hu : u < g.p := Nat.mod_lt _ (by omega)
  have hr : r < g.p := Nat.mod_lt _ (by omega)

  have top : g.tab < 2^(192*g.p) := by
    exact htop
  have hbit : t.testBit (192*((u+r) % g.p)) = true := by
    by_cases lt : u+r < g.p
    · rw [Nat.mod_eq_of_lt lt]
      simpa only [show 192*u+192*r=192*(u+r) by omega,
        decide_eq_false (show ¬192*g.p ≤ 192*(u+r) by omega),Bool.false_and,Bool.or_false] using H
    · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
      have no : t.testBit (192*u+192*r) = false := by
        unfold t
        rw [Nat.testBit_or,Nat.testBit_shiftRight]
        have zz := Nat.testBit_lt_two_pow (show g.tab < 2^(b.idx+(192*u+192*r)) from
          Nat.lt_of_lt_of_le top (Nat.pow_le_pow_right (by decide) (by omega)))
        rw [zz,Bool.false_or]
        split
        · rw [show (1:Nat) = 2^0 by rfl,Nat.testBit_two_pow]; simp; omega
        · simp
      rw [no,Bool.false_or,Bool.and_eq_true] at H
      rw [show 192*(u+r-g.p)=192*u+192*r-192*g.p by omega]
        <;> exact H.2
  unfold fetch
  rw [← eq,Nat.testBit_shiftRight,Nat.add_comm _ b.idx]
  rw [show leftVal b g.p g.e = u from rfl,show z^5 % g.p = r from rfl]
  unfold t at hbit
  rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftRight] at hbit
  rcases hbit with h|h
  · exact h
  · split at h
    next e =>
      rw [show (1:Nat)=2^0 by rfl,Nat.testBit_two_pow] at h
      simp at h
      exact False.elim (ne.elim (fun f => f e) (fun f => f (eq.symm.trans (by change (u+r) % g.p=0; omega))))
    next => simp at h

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def scan (x y n : Nat) (bs : List Small) (acc : Nat) : List Gate → Bool
  | [] => bs.all fun b => !(acc.testBit b.idx) || (x == b.x+70 && y == b.y+70)
  | g::gs =>
    let z := acc &&& fetch g x y n
    z == 0 || scan x y n bs z gs

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem readScan {bs : List Small} {b : Small} {x y n acc : Nat} {gs : List Gate}
    (m : b ∈ bs) (ok : Pass b x y n) (hit : acc.testBit b.idx = true)
    (v : gs.all (valid bs) = true) (s : scan x y n bs acc gs = true) :
    x = b.x + 70 ∧ y = b.y + 70 := by
  induction gs generalizing acc with
  | nil =>
    rw [scan,List.all_eq_true] at s
    simpa [hit] using s b m
  | cons g gs ih =>
    rw [List.all_cons,Bool.and_eq_true] at v
    have nextBit : (acc &&& fetch g x y n).testBit b.idx = true := by
      rw [Nat.testBit_and,hit,readGate v.1 m ok]; rfl
    rw [scan,Bool.or_eq_true] at s
    rcases s with h|h
    · rw [beq_iff_eq.mp h] at nextBit
      simp at nextBit
    · exact ih nextBit v.2 h
end Quint
