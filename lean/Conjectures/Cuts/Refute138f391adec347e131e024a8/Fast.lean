import Conjectures.Cuts.Refute138f391adec347e131e024a8.Verifier

namespace Sun35408.Fast

/- Each positive witness is a divisor or the algebraic code from Verifier.
   The blocks replace some of Singh's Fermat tests with trial divisors.
   They store one intermediate residue for each long squaring chain. -/

/-- Fold twice using 2^a = 1 - 2^b modulo n. The result may exceed n. -/
def fold (a b mask n v : ℕ) : ℕ :=
  let q := Nat.shiftRight v a
  let r := Nat.land v mask
  let z := Nat.sub (Nat.shiftLeft q b) q
  let h := Nat.shiftRight z a
  Nat.add (Nat.sub (Nat.add r n) (Nat.land z mask)) (Nat.sub (Nat.shiftLeft h b) h)

theorem fold_arith (p d v : ℕ) (hp : 0 < p) :
    v % p + (p+d) - (v / p * d) % p + (v / p * d) / p * d ≡ v [MOD p+d] := by
  set q := v / p
  set z := q*d
  set h := z / p
  have hv : v % p + p*q = v := Nat.mod_add_div v p
  have hz : z % p + p*h = z := Nat.mod_add_div z p
  have ht := Nat.mod_lt z hp
  have he : v % p + (p+d) - z % p + h*d + (p+d)*q = v + (p+d)*(1+h) := by
    rw [Nat.add_mul, Nat.mul_comm d q, Nat.mul_add, Nat.mul_one,
      Nat.add_mul p d h, Nat.mul_comm d h]
    omega
  unfold Nat.ModEq
  simpa only [Nat.add_mul_mod_self_left] using congrArg (fun x => x % (p+d)) he

theorem fold_spec (a b v : ℕ) :
    fold a b (2^a-1) (2^a + (2^b-1)) v ≡ v [MOD 2^a + (2^b-1)] := by
  have mulD (q : ℕ) : Nat.sub (Nat.shiftLeft q b) q = q * (2^b-1) := by
    show q <<< b - q = _
    rw [Nat.shiftLeft_eq, Nat.mul_sub_one]
  have divP (x : ℕ) : Nat.shiftRight x a = x / 2^a := Nat.shiftRight_eq_div_pow _ _
  have modP (x : ℕ) : Nat.land x (2^a-1) = x % 2^a := Nat.and_two_pow_sub_one_eq_mod x a
  simp only [fold, mulD, divP, modP]
  exact fold_arith _ _ _ (Nat.two_pow_pos _)

def step (a b mask n x : ℕ) : ℕ := fold a b mask n (Nat.pow x 2)

def eight (a b mask n x : ℕ) : ℕ :=
  step a b mask n (step a b mask n (step a b mask n (step a b mask n
    (step a b mask n (step a b mask n (step a b mask n (step a b mask n x)))))))

theorem eight_spec (a b mask n x : ℕ) (hm : mask = 2^a-1) (hn : n = 2^a+(2^b-1)) :
    eight a b mask n x ≡ x^256 [MOD n] := by
  have hs (y k : ℕ) (h : y ≡ x^k [MOD n]) :
      step a b mask n y ≡ x^(k*2) [MOD n] := by
    rw [pow_mul]
    refine Nat.ModEq.trans (b := y^2) ?_ (h.pow 2)
    subst mask n
    exact fold_spec a b (y^2)
  have hi : x ≡ x^1 [MOD n] := by rw [pow_one]
  exact hs _ _ (hs _ _ (hs _ _ (hs _ _ (hs _ _ (hs _ _ (hs _ _ (hs _ _ hi)))))))

def groups (a b mask n : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | i+1, x => Tot.force (eight a b mask n x) (groups a b mask n i)

theorem groups_spec (a b mask n : ℕ) (hm : mask = 2^a-1) (hn : n = 2^a+(2^b-1)) :
    ∀ i x, groups a b mask n i x ≡ x ^ 2 ^ (8*i) [MOD n] := by
  intro i
  induction i with
  | zero => intro x; simp [groups, Nat.ModEq]
  | succ i ih =>
    intro x
    rw [groups, Tot.force_eq]
    refine (ih _).trans ?_
    refine ((eight_spec a b mask n x hm hn).pow (2^(8*i))).trans ?_
    rw [← pow_mul, show 8 * (i + 1) = 8 + 8 * i by omega, pow_add]
    rfl

def loop (a b mask n i x : ℕ) : ℕ :=
  Tot.force (groups a b mask n (Nat.div i 8) x) (Cert.sqTail n (Nat.mod i 8))

theorem loop_spec (a b mask n i x : ℕ) (hm : mask = 2^a-1) (hn : n = 2^a+(2^b-1)) :
    loop a b mask n i x ≡ x ^ 2 ^ i [MOD n] := by
  rw [loop, Tot.force_eq]
  refine (Cert.sqTail_modEq _ _ _).trans ?_
  refine ((groups_spec _ _ _ _ hm hn (i/8) x).pow (2^(i % 8))).trans ?_
  rw [← pow_mul, ← pow_add, Nat.div_add_mod]

/-- Bound the number of cached shift reductions in one declaration.
    The remaining squarings use ordinary remainders. -/
def quota (a b len i : ℕ) : ℕ :=
  let lim := (50000000000 - 4*a*len) / (7*(a+b))
  if 32000 ≤ a ∧ 2*b+6 ≤ a then min i (i * lim / len) else 0

def segment (a b mask n len i x : ℕ) : ℕ :=
  Tot.force (quota a b len i) fun j =>
    Tot.force (loop a b mask n j x) (Cert.sqLoop n (i-j))

theorem segment_spec (a b mask n len i x : ℕ) (hm : mask = 2^a-1) (hn : n = 2^a+(2^b-1)) :
    segment a b mask n len i x ≡ x ^ 2 ^ i [MOD n] := by
  have hl : quota a b len i ≤ i := by
    unfold quota
    dsimp only
    split
    · exact min_le_left _ _
    · exact Nat.zero_le _
  rw [segment, Tot.force_eq, Tot.force_eq]
  refine (Cert.sqLoop_modEq _ _ _).trans ?_
  refine ((loop_spec _ _ _ _ _ _ hm hn).pow (2^(i-quota a b len i))).trans ?_
  rw [← pow_mul, ← pow_add, Nat.add_sub_of_le hl]

def modulus (a b : ℕ) : ℕ := Nat.add (Nat.pow 2 a) (Nat.sub (Nat.pow 2 b) 1)

theorem modulus_eq (a b : ℕ) : modulus a b = 2^a + 2^b - 1 :=
  (Nat.add_sub_assoc (Nat.two_pow_pos b) (2^a)).symm

def fails (n u v : ℕ) : Bool := Nat.ble 3 n && !(Nat.beq (Nat.mod (Nat.mul u v) n) (Nat.mod 4 n))

theorem fails_sound {a b u v : ℕ} (hu : u ≡ 2 ^ 2 ^ a [MOD modulus a b])
    (hv : v ≡ 2 ^ 2 ^ b [MOD modulus a b]) (hf : fails (modulus a b) u v = true) :
    ¬ (2^a + 2^b - 1).Prime := by
  rw [← modulus_eq]
  intro hp
  set n := modulus a b
  obtain ⟨ha,hf⟩ := Bool.and_eq_true_iff.mp hf
  have hn : 3 ≤ n := Nat.le_of_ble_eq_true ha
  have hc : Nat.Coprime 2 n := ((Nat.Prime.coprime_iff_not_dvd hp).2 fun hd => by
    have h := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega).symm
  have h1 := Nat.ModEq.pow_totient hc
  rw [Nat.totient_prime hp] at h1
  have h2 : 2 ^ a + 2 ^ b = n - 1 + 2 := by
    have e : n = 2^a + 2^b - 1 := modulus_eq a b
    omega
  have h3 : u*v ≡ 4 [MOD n] := by
    refine (hu.mul hv).trans ?_
    rw [← pow_add, h2, pow_add]
    simpa using h1.mul_right 4
  exact Nat.ne_of_beq_eq_false (Bool.not_eq_true' _ |>.mp hf) h3

def bad (a b : ℕ) : Bool :=
  Tot.force (modulus a b) fun n =>
    Tot.force (Nat.sub (Nat.pow 2 a) 1) fun mask =>
      Tot.force (segment a b mask n a b 2) fun v =>
        fails n (segment a b mask n a (a-b) v) v

theorem bad_sound (a b : ℕ) (hle : b ≤ a) (h : bad a b = true) :
    ¬ (2^a + 2^b - 1).Prime := by
  simp only [bad, Tot.force_eq] at h
  have hv := segment_spec a b (2^a-1) (modulus a b) a b 2 rfl rfl
  refine fails_sound ?_ hv h
  refine (segment_spec a b _ _ _ _ _ rfl rfl).trans ?_
  refine (hv.pow (2^(a-b))).trans ?_
  rw [← pow_mul, ← pow_add, Nat.add_sub_of_le hle]

/-- A stored residue lets the kernel check each half of the chain separately. -/
def first (a b w : ℕ) : Bool :=
  Tot.force (modulus a b) fun n =>
    Tot.force (Nat.sub (Nat.pow 2 a) 1) fun mask =>
      Nat.beq (Nat.mod (segment a b mask n ((a+b+1)/2) ((a+b)/2) 2) n) w

def last (a b w : ℕ) : Bool :=
  Tot.force (modulus a b) fun n =>
    Tot.force (Nat.sub (Nat.pow 2 a) 1) fun mask =>
      Nat.ble b a && fails n (segment a b mask n ((a+b+1)/2) (a-(a+b)/2) w) (segment a b mask n ((a+b+1)/2) b 2)

theorem checkpoint_sound {a b w : ℕ} (h : first a b w = true) (g : last a b w = true) :
    ¬ (2^a + 2^b - 1).Prime := by
  simp only [first, Tot.force_eq] at h
  simp only [last, Tot.force_eq, Bool.and_eq_true] at g
  have hle : b ≤ a := Nat.le_of_ble_eq_true g.1
  have hw : w ≡ 2 ^ 2 ^ ((a+b)/2) [MOD modulus a b] := by
    rw [← Nat.eq_of_beq_eq_true h]
    exact (Nat.mod_modEq _ _).trans (segment_spec a b _ _ _ _ _ rfl rfl)
  refine fails_sound ?_ (segment_spec a b _ _ _ _ _ rfl rfl) g.2
  refine (segment_spec a b _ _ _ _ _ rfl rfl).trans ?_
  refine (hw.pow (2^(a-(a+b)/2))).trans ?_
  rw [← pow_mul, ← pow_add, Nat.add_sub_of_le (show (a+b)/2 ≤ a by omega)]

def testAt (x y w : ℕ) : Bool :=
  if w = 0 ∧ x ≠ y then
    if x < y then bad (3*y) (3*x) else bad (3*x) (3*y)
  else test x y w

theorem testAt_sound {x y w : ℕ} (h : testAt x y w = true) :
    ¬ (8^x + 8^y - 1).Prime := by
  unfold testAt at h
  split at h
  · split at h
    · have hh := bad_sound (3*y) (3*x) (by omega) h
      rw [pow_mul, pow_mul, add_comm] at hh
      exact hh
    · have hh := bad_sound (3*x) (3*y) (by omega) h
      rw [pow_mul, pow_mul] at hh
      exact hh
  · exact test_sound h

def readAt (k : ℕ) (f : ℕ → ℕ → Bool) : Bool :=
  Tot.force (Tot.phi k) fun x =>
    Tot.force (Tot.phi (35408 - k)) fun y =>
      Nat.ble 1 x && (Nat.ble 1 y && f x (y/2))

theorem readAt_eq {k : ℕ} {f : ℕ → ℕ → Bool} (h : readAt k f = true) :
    f (Nat.totient k) (Nat.totient (35408-k)/2) = true := by
  simp only [readAt, Tot.force_eq, Bool.and_eq_true] at h
  obtain ⟨hk, hn, ok⟩ := h
  have hk' : Tot.phi k ≠ 0 := Nat.ne_of_gt (Nat.le_of_ble_eq_true hk)
  have hn' : Tot.phi (35408-k) ≠ 0 := Nat.ne_of_gt (Nat.le_of_ble_eq_true hn)
  rw [Tot.phi_sound k hk', Tot.phi_sound (35408-k) hn']
  exact ok

theorem splitBlock {k : ℕ} (w : ℕ)
    (h : readAt k (fun x y => first (3*x) (3*y) w) = true)
    (g : readAt k (fun x y => last (3*x) (3*y) w) = true) : covers k (k+1) := by
  have hc := checkpoint_sound (a := 3 * Nat.totient k)
    (b := 3 * (Nat.totient (35408-k)/2)) (w := w) (readAt_eq h) (readAt_eq g)
  rw [pow_mul, pow_mul] at hc
  intro j hl hh
  have hj : j = k := by omega
  subst j
  exact hc

def check : ℕ → List ℕ → Bool
  | _, [] => true
  | k, w :: rest => readAt k (fun x y => testAt x y w) && check (k+1) rest

theorem block {lo hi : ℕ} (ws : List ℕ) (len : lo + ws.length = hi)
    (ok : check lo ws = true) : covers lo hi := by
  induction ws generalizing lo with
  | nil =>
    simp only [List.length_nil] at len
    intro k hl hh
    omega
  | cons w ws ih =>
    simp only [List.length_cons] at len
    rw [check, Bool.and_eq_true] at ok
    intro k hl hh
    rcases hl.eq_or_lt with h | h
    · subst k
      exact testAt_sound (w := w) (readAt_eq ok.1)
    · exact ih (lo := lo + 1) (by omega) ok.2 k h hh

end Sun35408.Fast
