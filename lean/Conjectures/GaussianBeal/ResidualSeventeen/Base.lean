namespace G34

def spanB (f : Nat → Bool) (start : Nat) : Nat → Bool
  | 0 => true
  | n+1 => f (start+n) && spanB f start n

theorem readSpan {f : Nat → Bool} {l n i : Nat}
    (h : spanB f l n = true) (hl : l ≤ i) (hu : i < l+n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [spanB,Bool.and_eq_true] at h
    by_cases he : i = l+n
    · exact he.symm ▸ h.1
    · exact ih h.2 (by omega)

def cubeList (p : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => cubeList p k ||| (1 <<< (k^3 % p))

theorem cubeBit {i p n : Nat} (hi : i < n) :
    (cubeList p n).testBit (i^3 % p) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [cubeList,Nat.testBit_or,Bool.or_eq_true]
    by_cases h : i = n
    · right
      rw [h,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow]
      simp
    · exact Or.inl (ih (by omega))

def tile (m p : Nat) : Nat → Nat
  | 0 => m
  | k+1 => let u := tile m p k; u ||| (u <<< (p*2^k))

theorem readTile {m p i k : Nat} (h : m.testBit (i % p) = true)
    (hi : i < p*2^k) : (tile m p k).testBit i = true := by
  induction k generalizing i with
  | zero =>
    rw [Nat.pow_zero,Nat.mul_one] at hi
    rwa [Nat.mod_eq_of_lt hi] at h
  | succ k ih =>
    rw [tile,Nat.testBit_or,Bool.or_eq_true]
    by_cases hb : i < p*2^k
    · exact Or.inl (ih h hb)
    · right
      rw [Nat.testBit_shiftLeft,Bool.and_eq_true]
      have hle : p*2^k ≤ i := by omega
      have he : (i-p*2^k) % p = i % p := by
        rw [← Nat.add_mul_mod_self_left (i-p*2^k) p (2^k),Nat.sub_add_cancel hle]
      rw [Nat.pow_succ,← Nat.mul_assoc] at hi
      exact ⟨decide_eq_true hle,ih (he.symm ▸ h) (by omega)⟩

structure Gate where
  p : Nat
  e : Nat
  k : Nat
  m : Nat

def shiftBy (p e : Nat) := p - ((1+e)*13307) % p

def allowed (x y d : Nat) (g : Gate) : Bool :=
  decide (0 < g.p) && (g.e*g.e+1) % g.p == 0 &&
    decide (26615+g.p ≤ g.p*2^g.k) &&
    spanB (fun v => g.m.testBit v ||
      !(cubeList g.p g.p).testBit ((((x+g.e*y) % g.p)^d % g.p + g.p - v^5 % g.p) % g.p)) 0 g.p

def filterAt (g : Gate) (j : Nat) :=
  tile g.m g.p g.k >>> ((g.e*j+shiftBy g.p g.e) % g.p)

def Survive (x y d i j : Nat) : Prop :=
  ∀ p e : Nat, 0 < p → (e*e+1) % p = 0 → ∃ a : Nat, a < p ∧
    (a^3 + ((i+e*j+shiftBy p e) % p)^5) % p = ((x+e*y) % p)^d % p

theorem res_sub {u v w p : Nat} (hp : 0 < p) (h : (u+v) % p = w) :
    (w+p-v % p) % p = u % p := by
  rw [Nat.add_mod] at h
  have hu := Nat.mod_lt u hp
  have hv := Nat.mod_lt v hp
  by_cases ht : u % p+v % p < p
  · rw [Nat.mod_eq_of_lt ht] at h
    rw [show w+p-v % p=u % p+p by omega,Nat.add_mod_right,Nat.mod_mod]
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at h
    rw [show w+p-v % p=u % p by omega,Nat.mod_mod]

theorem gate_sound {x y d i j : Nat} {g : Gate} (ha : allowed x y d g = true)
    (hi : i < 26615) (h : Survive x y d i j) :
    (filterAt g j).testBit i = true := by
  simp only [allowed,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ha
  obtain ⟨⟨⟨hp,he⟩,hlen⟩,cert⟩ := ha
  obtain ⟨a,ha,eq⟩ := h g.p g.e hp he
  have hh := readSpan cert (Nat.zero_le _) (show (i+g.e*j+shiftBy g.p g.e) % g.p < 0+g.p by
    rw [Nat.zero_add]; exact Nat.mod_lt _ hp)
  rw [res_sub hp eq,cubeBit ha,Bool.not_true,Bool.or_false] at hh
  rw [filterAt,Nat.testBit_shiftRight]
  apply readTile
  · rw [Nat.mod_add_mod,Nat.add_comm _ i,← Nat.add_assoc]
    exact hh
  · have := Nat.mod_lt (g.e*j+shiftBy g.p g.e) hp
    omega

def row (j : Nat) : List Gate → Nat
  | [] => (1 <<< 26615)-1
  | g::gs => filterAt g j &&& row j gs

theorem row_sound {x y d i j : Nat} {gs : List Gate} (ha : gs.all (allowed x y d) = true)
    (hi : i < 26615) (h : Survive x y d i j) : (row j gs).testBit i = true := by
  induction gs with
  | nil =>
    rw [row,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hi
  | cons g gs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ha
    rw [row,Nat.testBit_and,Bool.and_eq_true]
    exact ⟨gate_sound ha.1 hi h,ih ha.2⟩

def flags (j : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | u::l => (if j == u.2 then 1 <<< u.1 else 0) ||| flags j l

theorem flags_sound {i j : Nat} {l : List (Nat × Nat)} (h : (flags j l).testBit i = true) :
    (i,j) ∈ l := by
  induction l with
  | nil => simp [flags] at h
  | cons u l ih =>
    rw [flags,Nat.testBit_or,Bool.or_eq_true] at h
    rw [List.mem_cons]
    rcases h with h|h
    · left
      split at h
      · rename_i hj
        rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow,decide_eq_true_eq] at h
        rw [← h,beq_iff_eq.mp hj]
      · simp at h
    · exact Or.inr (ih h)

def exam (gs : List Gate) (l : List (Nat × Nat)) (j : Nat) :=
  row j gs == flags j l

def Classified (x y d : Nat) (l : List (Nat × Nat)) : Prop :=
  ∀ i j : Nat, i < 26615 → j < 26615 → Survive x y d i j → (i,j) ∈ l

theorem certify {x y d : Nat} {l : List (Nat × Nat)} (gs : List Gate)
    (ha : gs.all (allowed x y d) = true)
    (hc : ∀ j : Nat, j < 26615 → exam gs l j = true) : Classified x y d l := by
  intro i j hi hj h
  apply flags_sound
  rw [← beq_iff_eq.mp (hc j hj)]
  exact row_sound ha hi h
end G34

