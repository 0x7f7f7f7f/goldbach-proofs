import Mathlib

/-!
Descent for squarefree congruent-number parameters.
We retain an auxiliary square on each side of the area equation so
normalization does not need any denominator cancellation.
-/

namespace CongNormal

private theorem primitive_odd {x y z : ℤ} (ht : PythagoreanTriple x y z)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hco : x.gcd y = 1) (hodd : x % 2 = 1) :
    ∃ m n : ℕ, 0 < n ∧ n < m ∧ Nat.Coprime m n ∧ m % 2 ≠ n % 2 ∧
      (m : ℤ)^2 + (n : ℤ)^2 = z ∧
      x * y = 2 * (m : ℤ) * n * (m + (n : ℤ)) * (m - (n : ℤ)) := by
  obtain ⟨m, n, hx', hy', hz', hcop, hpar, hm⟩ := ht.coprime_classification' hco hodd hz
  rw [hx'] at hx
  rw [hy'] at hy
  have hn : 0 < n := pos_of_mul_pos_right hy (by positivity)
  have hnm : n < m := by nlinarith
  lift m to ℕ using hm
  lift n to ℕ using hn.le
  refine ⟨m, n, by omega, by omega, hcop, by omega, hz'.symm, ?_⟩
  rw [hx', hy']
  ring

theorem regular (N a b c u v : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hu : 0 < u) (_hv : 0 < v) (ht : a^2 + b^2 = c^2) (he : a*b*u^2 = 2*N*v^2) :
    ∃ m n w : ℕ, 0 < n ∧ n < m ∧ Nat.Coprime m n ∧ m % 2 ≠ n % 2 ∧
      m^2+n^2 ≤ c ∧ 0 < w ∧ m*n*(m+n)*(m-n)*w^2 = N*v^2 := by
  have h : PythagoreanTriple a b c := by
    unfold PythagoreanTriple
    simp only [← sq]
    exact_mod_cast ht
  let d := Int.gcd (a : ℤ) b
  have hd : 0 < d := by
    unfold d
    rw [Int.gcd_natCast_natCast]
    exact Nat.gcd_pos_of_pos_left b ha
  have ha' : 0 < (a : ℤ) / d :=
    Int.ediv_pos_of_pos_of_dvd (by positivity) (by positivity) (Int.gcd_dvd_left _ _)
  have hb' : 0 < (b : ℤ) / d :=
    Int.ediv_pos_of_pos_of_dvd (by positivity) (by positivity) (Int.gcd_dvd_right _ _)
  have hc' : 0 < (c : ℤ) / d :=
    Int.ediv_pos_of_pos_of_dvd (by positivity) (by positivity) h.gcd_dvd
  have hco := Int.gcd_div_gcd_div_gcd (i := a) (j := b) hd
  have hex : ∃ m n : ℕ, 0 < n ∧ n < m ∧ Nat.Coprime m n ∧ m % 2 ≠ n % 2 ∧
      (m : ℤ)^2 + (n : ℤ)^2 = (c : ℤ) / d ∧
      ((a : ℤ) / d) * ((b : ℤ) / d) =
        2 * (m : ℤ) * n * (m + (n : ℤ)) * (m - (n : ℤ)) := by
    rcases h.normalize.even_odd_of_coprime hco with ⟨_, ho⟩ | ⟨ho, _⟩
    · rw [mul_comm ((a : ℤ) / d) ((b : ℤ) / d)]
      exact primitive_odd h.normalize.symm hb' ha' hc' (Int.gcd_comm _ _ |>.trans hco) ho
    · exact primitive_odd h.normalize ha' hb' hc' hco ho
  obtain ⟨m, n, hn, hnm, hcop, hpar, hsum, hprod⟩ := hex
  refine ⟨m, n, d*u, hn, hnm, hcop, hpar, ?_, by positivity, ?_⟩
  · exact_mod_cast hsum.le.trans (Int.ediv_le_self d (by positivity))
  · have hab : (a : ℤ) * b = (d : ℤ)^2 * (((a : ℤ) / d) * ((b : ℤ) / d)) := by
      rw [sq, mul_mul_mul_comm, Int.mul_ediv_cancel' (Int.gcd_dvd_left _ _),
        Int.mul_ediv_cancel' (Int.gcd_dvd_right _ _)]
    have he' : (a : ℤ) * b * (u : ℤ)^2 = 2 * (N : ℤ) * (v : ℤ)^2 := by exact_mod_cast he
    rw [hab, hprod] at he'
    apply Nat.cast_injective (R := ℤ)
    push_cast [Nat.cast_sub hnm.le]
    linarith only [he']

end CongNormal

namespace CongSplit

/-- The prime exponents of a squarefree part are determined by parity. -/
private theorem unique_part {A B u v : ℕ} (hA : Squarefree A) (hB : Squarefree B)
    (hu : 0 < u) (hv : 0 < v) (he : A * u ^ 2 = B * v ^ 2) : A = B := by
  apply Nat.eq_of_factorization_eq hA.ne_zero hB.ne_zero
  intro p
  have h := congrArg (fun k : ℕ => k.factorization p) he
  simp only [sq, Nat.factorization_mul hA.ne_zero (mul_pos hu hu).ne',
    Nat.factorization_mul hB.ne_zero (mul_pos hv hv).ne',
    Nat.factorization_mul hu.ne' hu.ne', Nat.factorization_mul hv.ne' hv.ne',
    Finsupp.add_apply] at h
  have ha := hA.natFactorization_le_one p
  have hb := hB.natFactorization_le_one p
  omega

/-- The four factors of the primitive parametrization are pairwise coprime,
so their squarefree parts multiply to the squarefree part of the product. -/
theorem split_four (N m n w v : ℕ) (hN : Squarefree N) (hn : 0 < n) (hm : n < m)
    (co : Nat.Coprime m n) (par : m % 2 ≠ n % 2) (hw : 0 < w) (hv : 0 < v)
    (he : m * n * (m + n) * (m - n) * w ^ 2 = N * v ^ 2) :
    ∃ a b c d x y z t : ℕ, a * b * c * d = N ∧ m = a * x ^ 2 ∧ n = b * y ^ 2 ∧
      m + n = c * z ^ 2 ∧ m - n = d * t ^ 2 := by
  have hsum : Nat.Coprime (m * n) (m + n) :=
    (Nat.coprime_self_add_right.mpr co).mul_left (Nat.coprime_add_self_right.mpr co.symm)
  have hcross : Nat.Coprime (m + n) (m - n) := by
    rw [show m - n = (m + n) - 2 * n by omega,
      Nat.coprime_self_sub_right (show 2 * n ≤ m + n by omega),
      Nat.coprime_mul_iff_right, Nat.coprime_two_right, Nat.odd_iff]
    exact ⟨by omega, Nat.coprime_add_self_left.mpr co⟩
  have hdiff : Nat.Coprime (m * n * (m + n)) (m - n) :=
    (((Nat.coprime_self_sub_right hm.le).mpr co).mul_left
      ((Nat.coprime_sub_self_right hm.le).mpr co.symm)).mul_left hcross
  obtain ⟨a, x, _, hx, ex, ha⟩ := Nat.sq_mul_squarefree_of_pos (hn.trans hm)
  obtain ⟨b, y, _, hy, ey, hb⟩ := Nat.sq_mul_squarefree_of_pos hn
  obtain ⟨c, z, _, hz, ez, hc⟩ := Nat.sq_mul_squarefree_of_pos (Nat.add_pos_right m hn)
  obtain ⟨d, t, _, ht, et, hd⟩ := Nat.sq_mul_squarefree_of_pos (Nat.sub_pos_of_lt hm)
  rw [mul_comm] at ex ey ez et
  refine ⟨a, b, c, d, x, y, z, t, ?_, ex.symm, ey.symm, ez.symm, et.symm⟩
  have da : a ∣ m := ⟨_, ex.symm⟩
  have db : b ∣ n := ⟨_, ey.symm⟩
  have dc : c ∣ m + n := ⟨_, ez.symm⟩
  have dd : d ∣ m - n := ⟨_, et.symm⟩
  have hab := (Nat.squarefree_mul (co.of_dvd da db)).mpr ⟨ha, hb⟩
  have habc := (Nat.squarefree_mul (hsum.of_dvd (mul_dvd_mul da db) dc)).mpr ⟨hab, hc⟩
  have habcd := (Nat.squarefree_mul
    (hdiff.of_dvd (mul_dvd_mul (mul_dvd_mul da db) dc) dd)).mpr ⟨habc, hd⟩
  refine unique_part habcd hN (show 0 < x * y * z * t * w by positivity) hv ?_
  calc
    a * b * c * d * (x * y * z * t * w) ^ 2 =
        a * x ^ 2 * (b * y ^ 2) * (c * z ^ 2) * (d * t ^ 2) * w ^ 2 := by ring
    _ = N * v ^ 2 := by rw [ex, ey, ez, et, he]

end CongSplit

/-!
Arithmetic at the primes of a normalized Pythagorean parameter pair.
At each prime congruent to 1 modulo 8 two different bipartitions have
square cross residues. The distinguished prime rules out three of the
four possible locations of the remaining squarefree factor.
-/

namespace CongLocal

section Field
variable {K : Type*} [Field K]

private lemma strip {a b x y k u : K}
    (hs : IsSquare k) (hk : k ≠ 0) (hu : u ≠ 0)
    (he : (a*x^2) * (b*y^2) = k * u^2) : IsSquare (a*b) := by
  have eq : a*b * (x*y)^2 = k*u^2 := by rw [← he]; ring
  have hn : (x*y)^2 ≠ 0 := right_ne_zero_of_mul (eq ▸ mul_ne_zero hk (pow_ne_zero _ hu))
  rw [← mul_div_cancel_right₀ (a*b) hn, eq]
  exact (hs.mul (IsSquare.sq _)).div (IsSquare.sq _)

lemma two_cuts {m n a b c d x y z t : K}
    (ha : m = a*x^2) (hb : n = b*y^2) (hc : m+n = c*z^2) (hd : m-n = d*t^2)
    (co : m = 0 → n ≠ 0) (neg : IsSquare (-1 : K)) (two : IsSquare (2 : K)) (hn : (2 : K) ≠ 0) :
    (a*c = 0 → IsSquare (b*d)) ∧ (b*d = 0 → IsSquare (a*c)) ∧
    (a*d = 0 → IsSquare (b*c)) ∧ (b*c = 0 → IsSquare (a*d)) := by
  have on : IsSquare (1 : K) := ⟨1, by simp⟩
  have nt : IsSquare (-2 : K) := by simpa using neg.mul two
  have za (h : a = 0) : m = 0 := by rw [ha, h, zero_mul]
  have zb (h : b = 0) : n = 0 := by rw [hb, h, zero_mul]
  have zc (h : c = 0) : m = -n := eq_neg_of_add_eq_zero_left (by rw [hc,h,zero_mul])
  have zd (h : d = 0) : m = n := sub_eq_zero.mp (by rw [hd,h,zero_mul])
  have uc (h : m = -n) : n ≠ 0 := fun e => co (by rw [h,e,neg_zero]) e
  have ud (h : m = n) : n ≠ 0 := fun e => co (h.trans e) e
  simp only [mul_eq_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (h|h)
    · apply strip (x := y) (y := t) neg (by simp) (co (za h))
      rw [← hb, ← hd, za h]; ring
    · apply strip (x := y) (y := t) nt (neg_ne_zero.mpr hn) (uc (zc h))
      rw [← hb, ← hd, zc h]; ring
  · rintro (h|h)
    · apply strip (x := x) (y := z) on one_ne_zero (show m ≠ 0 from fun e => co e (zb h))
      rw [← ha, ← hc, zb h]; ring
    · apply strip (x := x) (y := z) two hn (ud (zd h))
      rw [← ha, ← hc, zd h]; ring
  · rintro (h|h)
    · apply strip (x := y) (y := z) on one_ne_zero (co (za h))
      rw [← hb, ← hc, za h]; ring
    · apply strip (x := y) (y := z) two hn (ud (zd h))
      rw [← hb, ← hc, zd h]; ring
  · rintro (h|h)
    · apply strip (x := x) (y := t) on one_ne_zero (show m ≠ 0 from fun e => co e (zb h))
      rw [← ha, ← hd, zb h]; ring
    · apply strip (x := x) (y := t) two hn (uc (zc h))
      rw [← ha, ← hd, zc h]; ring

end Field

def Cross (a b : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ p ∣ a ∧ p % 8 = 1 ∧ ¬ IsSquare (b : ZMod p)

def Barrier (N : ℕ) : Prop :=
  ∀ a b : ℕ, a*b=N → a % 8 = 1 → 1 < a → 1 < b → Cross a b ∨ Cross b a

def Corners (m n a b c d : ℕ) : Prop :=
  ∃ x y z t : ℕ, m = a*x^2 ∧ n = b*y^2 ∧ m+n = c*z^2 ∧ m-n = d*t^2

variable {m n a b c d N : ℕ}

lemma nz {p : ℕ} (pr : p.Prime) (co : Nat.Coprime m n) :
    (m : ZMod p) = 0 → (n : ZMod p) ≠ 0 := by
  intro hm hn
  have hp := Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff ..).mp hm)
    ((ZMod.natCast_eq_zero_iff ..).mp hn)
  rw [co.gcd_eq_one] at hp
  exact pr.not_dvd_one hp

lemma cuts (mn : n ≤ m) (co : Nat.Coprime m n) (r : Corners m n a b c d)
    (p : ℕ) (pr : p.Prime) (p1 : p % 8=1) :
    (p ∣ a*c → IsSquare ((b*d : ℕ) : ZMod p)) ∧
    (p ∣ b*d → IsSquare ((a*c : ℕ) : ZMod p)) ∧
    (p ∣ a*d → IsSquare ((b*c : ℕ) : ZMod p)) ∧
    (p ∣ b*c → IsSquare ((a*d : ℕ) : ZMod p)) := by
  let _ : Fact p.Prime := ⟨pr⟩
  obtain ⟨x,y,z,t,ha,hb,hc,hd⟩ := r
  have h2 : (2 : ZMod p) ≠ 0 := by
    rw [← Nat.cast_ofNat (R := ZMod p) (n := 2), Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => (by omega : p ≠ 2) ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp h)
  simp only [← ZMod.natCast_eq_zero_iff, Nat.cast_mul]
  apply two_cuts (m := (m : ZMod p)) (n := n) (x := x) (y := y) (z := z) (t := t)
    _ _ _ _ (nz pr co) (ZMod.exists_sq_eq_neg_one_iff.mpr (by omega))
      ((ZMod.exists_sq_eq_two_iff (by omega)).mpr (Or.inl p1)) h2
  · rw [ha]; push_cast; rfl
  · rw [hb]; push_cast; rfl
  · rw [← Nat.cast_add, hc]; push_cast; rfl
  · rw [← Nat.cast_sub mn, hd]; push_cast; rfl

lemma no_cross (mn : n ≤ m) (co : Nat.Coprime m n) (r : Corners m n a b c d) :
    ¬(Cross (a*c) (b*d) ∨ Cross (b*d) (a*c)) ∧
    ¬(Cross (a*d) (b*c) ∨ Cross (b*c) (a*d)) := by
  constructor <;> rintro (⟨p,pr,hp,h1,u⟩|⟨p,pr,hp,h1,u⟩) <;>
    obtain ⟨e,f,g,h⟩ := cuts mn co r p pr h1 <;> solve_by_elim

private lemma split_nonsquare {K : Type} [Field K] {u v l : K} (hu : u ≠ 0)
    (hu' : IsSquare u) (hv : IsSquare v) (he : v = l*u) : IsSquare l := by
  rw [he] at hv
  simpa [hu] using hv.div hu'

lemma last_place (mn : n ≤ m) (co : Nat.Coprime m n) (r : Corners m n a b c d)
    (p : ℕ) (pr : p.Prime) (p3 : p % 8=3)
    (sing : (p ∣ a ∧ b=1 ∧ c=1 ∧ d=1) ∨
      (p ∣ c ∧ a=1 ∧ b=1 ∧ d=1) ∨ (p ∣ d ∧ a=1 ∧ b=1 ∧ c=1)) : False := by
  let _ : Fact p.Prime := ⟨pr⟩
  have neg : ¬ IsSquare (-1 : ZMod p) := fun h =>
    (ZMod.exists_sq_eq_neg_one_iff.mp h) (by omega)
  have two : ¬ IsSquare (2 : ZMod p) := by
    rw [ZMod.exists_sq_eq_two_iff (by omega)]
    omega
  obtain ⟨x,y,z,t,ha,hb,hc,hd⟩ := r
  have div (j : ℕ) (h : p ∣ j) : (j : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff ..).mpr h
  have A : (m : ZMod p) = a*(x:ZMod p)^2 := by rw [ha]; push_cast; rfl
  have B : (n : ZMod p) = b*(y:ZMod p)^2 := by rw [hb]; push_cast; rfl
  have C : (m : ZMod p) + n = c*(z:ZMod p)^2 := by rw [← Nat.cast_add,hc]; push_cast; rfl
  have D : (m : ZMod p) - n = d*(t:ZMod p)^2 := by rw [← Nat.cast_sub mn,hd]; push_cast; rfl
  rcases sing with ⟨h,rfl,rfl,rfl⟩|⟨h,rfl,rfl,rfl⟩|⟨h,rfl,rfl,rfl⟩
  · rw [div _ h,zero_mul] at A
    rw [Nat.cast_one,one_mul] at B D
    apply neg
    apply split_nonsquare (nz pr co A) (B.symm ▸ IsSquare.sq _)
      (show IsSquare ((m:ZMod p)-n) by rw [D]; exact IsSquare.sq _)
    rw [A]; ring
  · rw [div _ h,zero_mul] at C
    rw [Nat.cast_one,one_mul] at A B
    have mn' := eq_neg_of_add_eq_zero_left C
    apply neg
    apply split_nonsquare (u := (n:ZMod p)) (v := (m:ZMod p)) _
      (by rw [B]; exact IsSquare.sq _) (by rw [A]; exact IsSquare.sq _) (by rw [mn']; ring)
    exact fun e => nz pr co (by rw [mn',e,neg_zero]) e
  · rw [div _ h,zero_mul] at D
    rw [Nat.cast_one,one_mul] at B C
    have mn' := sub_eq_zero.mp D
    apply two
    apply split_nonsquare (u := (n:ZMod p)) (v := (m:ZMod p)+n) _
      (by rw [B]; exact IsSquare.sq _) (by rw [C]; exact IsSquare.sq _) (by rw [mn']; ring)
    exact fun e => nz pr co (mn'.trans e) e


private lemma sq8 (x : ℕ) : x^2 % 8 = 0 ∨ x^2 % 8 = 1 ∨ x^2 % 8 = 4 := by
  have e := Nat.pow_mod x 2 8
  rw [e]
  have h := Nat.mod_lt x (by decide : 0 < 8)
  interval_cases x % 8 <;> decide

private lemma shape {a : ℕ} (h : a % 8=1 ∨ a % 8=3) (x : ℕ) :
    a*x^2 % 8 = a % 8 ∨ a*x^2 % 4 = 0 := by
  have he := Nat.mul_mod a (x^2) 8
  rcases h with h|h <;> rcases sq8 x with t|t|t <;> rw [h,t] at he <;>
    norm_num at he <;> omega

lemma corner8 (mn : n ≤ m) (par : m % 2 ≠ n % 2) (r : Corners m n a b c d)
    (ha : a % 8=1 ∨ a % 8=3) (hb : b % 8=1 ∨ b % 8=3)
    (hc : c % 8=1 ∨ c % 8=3) (hd : d % 8=1 ∨ d % 8=3) :
    a*c % 8=1 ∧ a*d % 8=1 := by
  obtain ⟨x,y,z,t,hx,hy,hz,ht⟩ := r
  have A := shape ha x
  have B := shape hb y
  have C := shape hc z
  have D := shape hd t
  rw [← hx] at A
  rw [← hy] at B
  rw [← hz] at C
  rw [← ht] at D
  clear hx hy hz ht
  have hu : (m+n) % 8 = c % 8 := C.resolve_right (by clear * - par; omega)
  have hv : (m-n) % 8 = d % 8 := D.resolve_right (by clear * - par mn; omega)
  clear C D
  have ho : m % 4 ≠ 0 := by
    clear * - hu hv hc hd mn
    have h1 : 0 < (m+n) % 8 ∧ (m+n) % 8 ≤ 3 := by omega
    have h2 : 0 < (m-n) % 8 ∧ (m-n) % 8 ≤ 3 := by omega
    clear * - h1 h2 mn
    omega
  have hm := A.resolve_right ho
  have he : n % 4 = 0 := by clear * - B hm ha hb par; omega
  have hw : a % 8 = c % 8 ∧ a % 8 = d % 8 := by
    clear * - hm he hu hv ha hc hd mn
    omega
  rw [Nat.mul_mod a c, Nat.mul_mod a d, ← hw.1, ← hw.2]
  rcases ha with h|h <;> rw [h] <;> decide


lemma force (bar : Barrier N) (hN : 0 < N) (eq : a*b=N) (res : a % 8=1)
    (hx : ¬(Cross a b ∨ Cross b a)) : a=1 ∨ b=1 := by
  have h : 0 < a*b := eq.symm ▸ hN
  have hp := Nat.pos_of_mul_pos_right h
  have hq := Nat.pos_of_mul_pos_left h
  by_contra! f
  exact hx (bar a b eq res (by omega) (by omega))

def Residues (N : ℕ) := ∀ a : ℕ, a ∣ N → a % 8=1 ∨ a % 8=3
def Witness (N : ℕ) := ∃ p : ℕ, p.Prime ∧ p ∣ N ∧ p % 8=3

theorem location (mn : n ≤ m) (co : Nat.Coprime m n) (par : m % 2 ≠ n % 2)
    (r : Corners m n a b c d) (eq : a*b*c*d=N)
    (hN : 0 < N) (hr : Residues N) (hw : Witness N) (bar : Barrier N) :
    a=1 ∧ b=N ∧ c=1 ∧ d=1 := by
  have ha := hr a (by rw [← eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _)
  have hb := hr b (by rw [← eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left ..) _) _)
  have hc := hr c (by rw [← eq]; exact dvd_mul_of_dvd_left (dvd_mul_left ..) _)
  have hd := hr d (by rw [← eq]; exact dvd_mul_left ..)
  obtain ⟨hu,hv⟩ := corner8 mn par r ha hb hc hd
  obtain ⟨hx,hy⟩ := no_cross mn co r
  have s := force bar hN (show a*c*(b*d)=N by rw [← eq]; ring) hu hx
  have t := force bar hN (show a*d*(b*c)=N by rw [← eq]; ring) hv hy
  obtain ⟨p,pr,hp,p3⟩ := hw
  have h := last_place mn co r p pr p3
  have q (i j : ℕ) : i*j=1 ↔ i=1 ∧ j=1 := by
    refine ⟨fun e => ⟨Nat.eq_one_of_dvd_one ?_,Nat.eq_one_of_dvd_one ?_⟩, ?_⟩
    · rw [← e]; exact dvd_mul_right ..
    · rw [← e]; exact dvd_mul_left ..
    · rintro ⟨rfl,rfl⟩; rfl
  simp only [q] at s t
  rcases s with ⟨ga,gc⟩|⟨gb,gd⟩ <;> rcases t with ⟨fa,fd⟩|⟨fb,fc⟩
  · exact ⟨ga, by simpa [ga,gc,fd] using eq, gc, fd⟩
  · exact (h (.inr (.inr ⟨by simpa [← eq, ga,gc,fb] using hp, ga, fb, gc⟩))).elim
  · exact (h (.inr (.inl ⟨by simpa [← eq, fa,gb,gd] using hp, fa, gb, gd⟩))).elim
  · exact (h (.inl ⟨by simpa [← eq, gb,fc,gd] using hp, gb, fc, gd⟩)).elim

end CongLocal

namespace CongGeometry

open WeierstrassCurve

-- Multiply the three sides by x.den². The area then gains the square of this factor.
private theorem triangle {N : ℕ} (hn : 0 < N) {x y : ℚ}
    (h : y ^ 2 = x * (x ^ 2 - (N : ℚ) ^ 2)) (hy : y ≠ 0) :
    ∃ a b c u v : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < u ∧ 0 < v ∧
      a ^ 2 + b ^ 2 = c ^ 2 ∧ a * b * u ^ 2 = 2 * N * v ^ 2 := by
  let a : ℤ := x.num ^ 2 - ((N : ℤ) * x.den) ^ 2
  let b : ℤ := 2 * (N : ℤ) * x.den * x.num
  let c : ℤ := x.num ^ 2 + ((N : ℤ) * x.den) ^ 2
  let v : ℤ := y.num * (x.den : ℤ) ^ 2
  have hpy : a.natAbs ^ 2 + b.natAbs ^ 2 = c.natAbs ^ 2 := by
    apply Nat.cast_injective (R := ℤ)
    rw [Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow,
      Int.natAbs_pow_two, Int.natAbs_pow_two, Int.natAbs_pow_two]
    unfold a b c
    ring
  have harea : a * b * (y.den : ℤ) ^ 2 = 2 * (N : ℤ) * v ^ 2 := by
    apply Int.cast_injective (α := ℚ)
    unfold a b v
    push_cast
    rw [← Rat.mul_den_eq_num x, ← Rat.mul_den_eq_num y]
    linear_combination -2 * (N : ℚ) * (x.den : ℚ) ^ 4 * (y.den : ℚ) ^ 2 * h
  have har : a.natAbs * b.natAbs * y.den ^ 2 = 2 * N * v.natAbs ^ 2 := by
    simpa [Int.natAbs_mul] using congrArg Int.natAbs harea
  have hv : 0 < v.natAbs :=
    Int.natAbs_pos.mpr (mul_ne_zero (Rat.num_ne_zero.mpr hy)
      (pow_ne_zero _ (Nat.cast_ne_zero.mpr x.den_ne_zero)))
  have hab : 0 < a.natAbs * b.natAbs := by
    apply Nat.pos_of_mul_pos_right (b := y.den ^ 2)
    rw [har]
    positivity
  have ha := Nat.pos_of_mul_pos_right hab
  have hb := Nat.pos_of_mul_pos_left hab
  have hc : 0 < c.natAbs := by
    have hc2 : 0 < c.natAbs ^ 2 := by rw [← hpy]; positivity
    exact Nat.pos_of_ne_zero (fun h0 => by simp [h0] at hc2)
  exact ⟨_, _, _, _, _, ha, hb, hc, y.den_pos, hv, hpy, har⟩

theorem curve (N : ℕ) (hn : 0 < N)
    (ht : ∀ a b c u v : ℕ, 0 < a → 0 < b → 0 < c → 0 < u → 0 < v →
      a ^ 2 + b ^ 2 = c ^ 2 → a * b * u ^ 2 = 2 * N * v ^ 2 → False)
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (u : WeierstrassCurve.VariableChange ℚ)
    (hu : u • E = (⟨0, 0, 0, -((N : ℚ) ^ 2), 0⟩ : WeierstrassCurve ℚ)) :
    (∀ P : E.toAffine.Point, (2 : ℤ) • P = 0) ∧ Module.rank ℤ E.toAffine.Point = 0 := by
  let W : WeierstrassCurve ℚ := ⟨0, 0, 0, -((N : ℚ) ^ 2), 0⟩
  change u • E = W at hu
  -- An affine origin on any transformed model comes from a point (v.r, v.t) on W.
  have horigin (v : VariableChange ℚ) (hv : (v • W).a₆ = 0) : (v • W).a₃ = 0 := by
    rw [variableChange_a₆] at hv
    have he := (mul_eq_zero.mp hv).resolve_left (pow_ne_zero _ (Units.ne_zero _))
    have hxy : v.t ^ 2 = v.r * (v.r ^ 2 - (N : ℚ) ^ 2) := by
      dsimp [W] at he
      linear_combination -he
    have ht0 : v.t = 0 := by
      by_contra hne
      obtain ⟨a, b, c, d, e, ha, hb, hc, hd, he', hpy, har⟩ := triangle hn hxy hne
      exact ht a b c d e ha hb hc hd he' hpy har
    simp [variableChange_a₃, W, ht0]
  have hdouble (P : E.toAffine.Point) : (2 : ℤ) • P = 0 := by
    rw [two_zsmul, ← eq_neg_iff_add_eq_zero]
    cases P with
    | zero => rfl
    | some x y h =>
      -- Translate the chosen point to the origin and read off its vertical tangent.
      let g : VariableChange ℚ := ⟨1, x, 0, y⟩
      have hg : g • E = (g * u⁻¹) • W := by rw [mul_smul, ← hu, inv_smul_smul]
      have h6 : (g • E).a₆ = 0 :=
        Affine.equation_zero.mp ((Affine.equation_iff_variableChange x y).mp h.1)
      have h3 : (g • E).a₃ = 0 := by
        rw [hg] at h6 ⊢
        exact horigin _ h6
      simp [variableChange_a₃, g] at h3
      rw [Affine.Point.neg_some, Affine.Point.some.injEq]
      refine ⟨rfl, ?_⟩
      unfold Affine.negY
      linear_combination h3
  exact ⟨hdouble, rank_eq_zero_iff.mpr fun P => ⟨2, by norm_num, hdouble P⟩⟩

end CongGeometry

namespace CongLocal

/-- The two residual squares give the new legs by sum and difference.
There is no need to divide those legs by two. -/
theorem no_triangle (N : ℕ) (hs : Squarefree N) (hr : Residues N) (hw : Witness N)
    (bar : Barrier N) :
    ∀ a b c u v : ℕ, 0 < a → 0 < b → 0 < c → 0 < u → 0 < v →
      a^2 + b^2 = c^2 → a*b*u^2 = 2*N*v^2 → False := by
  have hN : 0 < N := Nat.pos_of_ne_zero hs.ne_zero
  intro A B C U V
  induction C using Nat.strong_induction_on generalizing A B U V with
  | ind C ih =>
    intro hA hB hC hU hV ht he
    obtain ⟨m,n,w,hn,hm,co,par,sz,pos,eq⟩ :=
      CongNormal.regular N A B C U V hA hB hC hU hV ht he
    obtain ⟨a,b,c,d,x,y,z,t,prod,hx,hy,hz,ht⟩ :=
      CongSplit.split_four N m n w V hs hn hm co par pos hV eq
    have r : Corners m n a b c d := ⟨x,y,z,t,hx,hy,hz,ht⟩
    obtain ⟨rfl,rfl,rfl,rfl⟩ := location hm.le co par r prod hN hr hw bar
    rw [one_mul] at hx hz ht
    have hx0 : 0 < x := by
      by_contra! h
      have : x = 0 := by omega
      simp [this] at hx; omega
    have hy0 : 0 < y := by
      by_contra! h
      have : y = 0 := by omega
      simp [this] at hy; omega
    have tz : t < z := by
      have hs : t^2 < z^2 := by omega
      exact lt_of_not_ge (fun h => hs.not_ge (Nat.pow_le_pow_left h _))
    have smaller : 2*x < C := by
      have h1 : x ≤ m := by rw [hx]; exact Nat.le_self_pow (by decide) _
      have h2 : 2*m ≤ m^2 := by nlinarith [show 2 ≤ m by omega]
      have h3 : 0 < n^2 := by positivity
      omega
    refine ih (2*x) smaller (z+t) (z-t) 1 y (by omega) (by omega)
      (by positivity) (by decide) hy0 ?_ ?_
    · have sub : z-t+t = z := Nat.sub_add_cancel tz.le
      have eq' : z^2+t^2 = 2*x^2 := by omega
      nlinarith only [eq', congrArg (fun j : ℕ => j^2) sub,
        congrArg (fun j : ℕ => j*t) sub]
    · have eq' : (z+t)*(z-t) = z^2 - t^2 := by
        rw [mul_comm, Nat.sub_mul, Nat.mul_add, Nat.mul_add, mul_comm t z, sq, sq]
        omega
      rw [eq', one_pow, mul_one, mul_assoc, ← hy]
      omega

end CongLocal

theorem Conjectures.Bsd.CongruentDivisorCuts : (by
  classical
  exact
    ∀ N : ℕ, Squarefree N →
      (∀ a : ℕ, a ∣ N → a % 8 = 1 ∨ a % 8 = 3) →
      (∃ p : ℕ, Nat.Prime p ∧ p ∣ N ∧ p % 8 = 3) →
      (let W := fun a b : ℕ =>
         ∃ r : ℕ, Nat.Prime r ∧ r ∣ a ∧ r % 8 = 1 ∧ ¬ IsSquare (b : ZMod r)
       ∀ a b : ℕ, a * b = N → a % 8 = 1 → 1 < a → 1 < b → W a b ∨ W b a) →
      ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (u : WeierstrassCurve.VariableChange ℚ),
        u • E = (⟨0, 0, 0, -((N : ℚ) ^ 2), 0⟩ : WeierstrassCurve ℚ) →
        (∀ P : E.toAffine.Point, (2 : ℤ) • P = 0) ∧ Module.rank ℤ E.toAffine.Point = 0) := by
  intro N hs hr hw bar
  exact CongGeometry.curve N (Nat.pos_of_ne_zero hs.ne_zero)
    (CongLocal.no_triangle N hs hr hw bar)
