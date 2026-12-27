namespace Sept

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
  | k+1 => fifthList p k ||| (1 <<< (672*(k^5 % p)))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem fifthBit {i p n : Nat} (hi : i < n) :
    (fifthList p n).testBit (672*(i^5 % p)) = true := by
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
  let v := (t ||| (t <<< (672*g.p))) >>> (672*u)
  v &&& k == k

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def valid (bs : List Small) (g : Gate) :=
  decide (1 < g.p) && ((g.e*g.e+1) % g.p == 0) && (bs.all (verify g) && decide (g.tab < 2^(672*g.p)))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def Pass (b : Small) (x y n : Nat) : Prop :=
  ∀ p e : Nat, 1 < p → (e*e+1) % p = 0 →
    ∃ z : Nat, z < p ∧
      (leftVal b p e + z^5 % p) % p = ((x+e*y+(p-(1+e)*80 % p)) % p)^n % p ∧
      (leftVal b p e ≠ 0 ∨ ((x+e*y+(p-(1+e)*80 % p)) % p)^n % p ≠ 0)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def fetch (g : Gate) (x y n : Nat) :=
  g.tab >>> (672*(((x+g.e*y+(g.p-(1+g.e)*80 % g.p)) % g.p)^n % g.p))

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
  have ht : ((t ||| (t <<< (672*g.p))) >>> (672*u)) &&& k = k := beq_iff_eq.mp hv
  have hc : k.testBit (672*r) = true := fifthBit hz
  have H := congrArg (fun w : Nat => w.testBit (672*r)) ht
  rw [Nat.testBit_and,hc,Bool.and_true,Nat.testBit_shiftRight,Nat.testBit_or,
    Nat.testBit_shiftLeft] at H
  have hu : u < g.p := Nat.mod_lt _ (by omega)
  have hr : r < g.p := Nat.mod_lt _ (by omega)

  have top : g.tab < 2^(672*g.p) := by
    exact htop
  have hbit : t.testBit (672*((u+r) % g.p)) = true := by
    by_cases lt : u+r < g.p
    · rw [Nat.mod_eq_of_lt lt]
      simpa only [show 672*u+672*r=672*(u+r) by omega,
        decide_eq_false (show ¬672*g.p ≤ 672*(u+r) by omega),Bool.false_and,Bool.or_false] using H
    · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
      have no : t.testBit (672*u+672*r) = false := by
        unfold t
        rw [Nat.testBit_or,Nat.testBit_shiftRight]
        have zz := Nat.testBit_lt_two_pow (show g.tab < 2^(b.idx+(672*u+672*r)) from
          Nat.lt_of_lt_of_le top (Nat.pow_le_pow_right (by decide) (by omega)))
        rw [zz,Bool.false_or]
        split
        · rw [show (1:Nat) = 2^0 by rfl,Nat.testBit_two_pow]; simp; omega
        · simp
      rw [no,Bool.false_or,Bool.and_eq_true] at H
      rw [show 672*(u+r-g.p)=672*u+672*r-672*g.p by omega]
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
  | [] => bs.all fun b => !(acc.testBit b.idx) || (x == b.x+80 && y == b.y+80)
  | g::gs =>
    let z := acc &&& fetch g x y n
    z == 0 || scan x y n bs z gs

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem readScan {bs : List Small} {b : Small} {x y n acc : Nat} {gs : List Gate}
    (m : b ∈ bs) (ok : Pass b x y n) (hit : acc.testBit b.idx = true)
    (v : gs.all (valid bs) = true) (s : scan x y n bs acc gs = true) :
    x = b.x + 80 ∧ y = b.y + 80 := by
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

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def eligible (n : Nat) := decide (7 ≤ n) && spanB (fun t => n % t != 0) 2 (n-2)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def flags (m : Nat) : List Small → Nat
  | [] => 0
  | b::s => (if b.m == m && decide (b.idx < 672) && decide (b.y < 80)
              then 1 <<< (80*b.x+b.y) else 0) ||| flags m s

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem readFlags {x y m : Nat} {s : List Small} (hy : y < 80)
    (h : (flags m s).testBit (80*x+y) = true) :
    ∃ b ∈ s, b.x = x ∧ b.y = y ∧ b.m = m ∧ b.idx < 672 := by
  induction s with
  | nil => simp [flags] at h
  | cons b s ih =>
    rw [flags,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · split at h
      next e =>
        simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at e
        rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow,decide_eq_true_eq] at h
        exact ⟨b,by simp,by omega,by omega,e.1.1,e.1.2⟩
      next => simp at h
    · obtain ⟨c,mem,p⟩ := ih h
      exact ⟨c,List.mem_cons_of_mem _ mem,p⟩

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def distance (i : Nat) := (i-80)+(80-i)
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def examine (bs : List Small) (gs : List Gate) (n x y : Nat) :=
  let v := (distance x)^2+(distance y)^2
  decide (v < 2) || decide (2^88 ≤ v^n) || scan x y n bs (2^672-1) gs

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def square (bs : List Small) (gs : List Gate) (n r : Nat) (l count : Nat) :=
  spanB (fun x => spanB (examine bs gs n x) (80-r) (2*r+1)) l count
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def radius : Nat → Nat
  | 7 => 78
  | 11 => 15
  | 13 => 10
  | 17 => 6
  | 19 => 4
  | 23 => 3
  | 29 => 2
  | 31 => 2
  | 37 => 2
  | 41 => 2
  | 43 => 2
  | 47 => 1
  | 53 => 1
  | 59 => 1
  | 61 => 1
  | 67 => 1
  | 71 => 1
  | 73 => 1
  | 79 => 1
  | 83 => 1
  | _ => 0

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def checked (bs : List Small) (gs : List Gate) (n : Nat) :=
  let r := radius n
  !eligible n || (decide (r ≤ 80) && decide (2^88 ≤ (r+1)^(2*n)) &&
    square bs gs n r (80-r) (2*r+1))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def Safe (bs : List Small) : Prop :=
  ∀ b ∈ bs, ∀ x y n : Nat, b.idx < 672 → n < 88 → eligible n = true →
    80-radius n ≤ x → x < 80-radius n+(2*radius n+1) →
    80-radius n ≤ y → y < 80-radius n+(2*radius n+1) →
    2 ≤ (distance x)^2+(distance y)^2 → ((distance x)^2+(distance y)^2)^n < 2^88 →
    Pass b x y n → x = b.x+80 ∧ y = b.y+80

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem certified {bs : List Small} {gs : List Gate} (ok : gs.all (valid bs) = true)
    (all : ∀ n : Nat, n < 88 → checked bs gs n = true) : Safe bs := by
  intro b mem x y n idx hn elig xl xu yl yu lo hi pass
  have h := all n hn
  simp only [checked,elig,Bool.not_true,Bool.false_or,Bool.and_eq_true] at h
  have hh := h.2
  unfold square at hh
  have row := readSpan hh xl xu
  have t := readSpan row yl yu
  simp only [examine,decide_eq_false (Nat.not_lt_of_le lo),
    decide_eq_false (Nat.not_le_of_lt hi), Bool.false_or] at t
  have hit : Nat.testBit (2^672-1) b.idx = true := by rw [Nat.testBit_two_pow_sub_one];simp [idx]
  exact readScan mem pass hit ok t

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem glue {f : Nat → Bool} {l a b : Nat} (p : spanB f l a = true)
    (q : spanB f (l+a) b = true) : spanB f l (a+b) = true := by
  induction b with
  | zero => exact p
  | succ b ih =>
    rw [spanB,Bool.and_eq_true] at q
    rw [Nat.add_succ,spanB,Bool.and_eq_true,← Nat.add_assoc]
    exact ⟨q.1,ih q.2⟩
end Sept
