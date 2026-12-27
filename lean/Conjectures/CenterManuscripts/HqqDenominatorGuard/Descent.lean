import Mathlib
import Conjectures.Bsd.CongruentDivisorCuts
import Conjectures.CenterManuscripts.HqqDenominatorGuard.PrimePairs

section
/-! The two-prime specialization of the four coprime factors from a primitive
right triangle. The mod-eight constraint leaves only two local obstructions. -/

namespace HqqTwin.TwinDown

variable {p q m n a b c d : ℕ}

theorem squarefree (h : Pair p q) : Squarefree (p * q) := by
  have hp := h.p8
  have hq := h.q8
  have co := (Nat.coprime_primes h.pp h.qp).mpr (by omega)
  exact (Nat.squarefree_mul co).mpr ⟨h.pp.prime.squarefree, h.qp.prime.squarefree⟩

private theorem split_product (h : Pair p q) (hprod : a * b = p * q) :
    (a = 1 ∧ b = p * q) ∨ (a = p ∧ b = q) ∨
    (a = q ∧ b = p) ∨ (a = p * q ∧ b = 1) := by
  have hd : p ∣ a * b := hprod.symm ▸ dvd_mul_right p q
  rcases h.pp.dvd_mul.mp hd with ha | hb
  · obtain ⟨t, rfl⟩ := ha
    rw [mul_assoc] at hprod
    have ht := Nat.eq_of_mul_eq_mul_left h.pp.pos hprod
    rcases (Nat.dvd_prime h.qp).mp (show t ∣ q from ⟨b, ht.symm⟩) with h1 | h1
    · subst t
      rw [one_mul] at ht
      exact .inr (.inl ⟨mul_one p, ht⟩)
    · subst t
      have hb1 := Nat.eq_of_mul_eq_mul_left h.qp.pos (ht.trans (mul_one q).symm)
      exact .inr (.inr (.inr ⟨rfl, hb1⟩))
  · obtain ⟨t, rfl⟩ := hb
    rw [mul_left_comm] at hprod
    have ht := Nat.eq_of_mul_eq_mul_left h.pp.pos hprod
    rcases (Nat.dvd_prime h.qp).mp (show a ∣ q from ⟨t, ht.symm⟩) with h1 | h1
    · subst a
      rw [one_mul] at ht
      exact .inl ⟨rfl, by rw [ht]⟩
    · subst a
      have ht1 := Nat.eq_of_mul_eq_mul_left h.qp.pos (ht.trans (mul_one q).symm)
      exact .inr (.inr (.inl ⟨rfl, by rw [ht1, mul_one]⟩))

private theorem square_mod (x : ℕ) : x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 1 ∨ x ^ 2 % 8 = 4 := by
  rw [Nat.pow_mod x 2 8]
  have h := Nat.mod_lt x (by decide : 0 < 8)
  interval_cases x % 8 <;> decide

private theorem shape (a x : ℕ) :
    a * x ^ 2 % 8 = a % 8 ∨ a * x ^ 2 % 4 = 0 := by
  rcases square_mod x with h | h | h
  · right
    have hd : 4 ∣ x ^ 2 := Nat.dvd_of_mod_eq_zero (by omega)
    exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hd _)
  · left
    rw [Nat.mul_mod, h, mul_one, Nat.mod_mod]
  · right
    have hd : 4 ∣ x ^ 2 := Nat.dvd_of_mod_eq_zero (by omega)
    exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hd _)

/-- Exactly one of m,n is divisible by four. Thus c and d are equal modulo
eight when m is odd, and opposite modulo eight when n is odd. -/
private theorem parity (mn : n ≤ m) (par : m % 2 ≠ n % 2)
    (r : CongLocal.Corners m n a b c d) :
    (m % 8 = a % 8 ∨ m % 4 = 0) ∧ (n % 8 = b % 8 ∨ n % 4 = 0) ∧
    (m + n) % 8 = c % 8 ∧ (m - n) % 8 = d % 8 := by
  obtain ⟨x,y,z,t,hx,hy,hz,ht⟩ := r
  have h₁ := shape a x
  have h₂ := shape b y
  have h₃ := shape c z
  have h₄ := shape d t
  rw [← hx] at h₁
  rw [← hy] at h₂
  rw [← hz] at h₃
  rw [← ht] at h₄
  exact ⟨h₁, h₂, h₃.resolve_right (by omega), h₄.resolve_right (by omega)⟩

private theorem prime_pair {r : ℕ} (hr : r.Prime) (e : a * b = r) :
    (a = 1 ∧ b = r) ∨ (a = r ∧ b = 1) := by
  rcases (Nat.dvd_prime hr).mp (show a ∣ r from ⟨b, e.symm⟩) with ha | ha
  · exact .inl ⟨ha, by simpa only [ha, one_mul] using e⟩
  · rw [ha] at e
    exact .inr ⟨ha, Nat.eq_of_mul_eq_mul_left hr.pos (e.trans (mul_one r).symm)⟩

private theorem one_pair (h : a * b = 1) : a = 1 ∧ b = 1 := by
  exact ⟨Nat.eq_one_of_dvd_one (h ▸ dvd_mul_right a b),
    Nat.eq_one_of_dvd_one (h ▸ dvd_mul_left b a)⟩

private theorem not_cross (h : Pair p q) (co : Nat.Coprime m n)
    (r : CongLocal.Corners m n p q 1 1) : False := by
  let _ : Fact p.Prime := ⟨h.pp⟩
  obtain ⟨x, y, z, t, hx, hy, hz, _⟩ := r
  have hm : (m : ZMod p) = 0 := by
    rw [ZMod.natCast_eq_zero_iff, hx]
    exact dvd_mul_right ..
  have hn := CongLocal.nz h.pp co hm
  have hs : IsSquare (n : ZMod p) := by
    have he := congrArg (fun k : ℕ => (k : ZMod p)) hz
    simp only [Nat.cast_add, Nat.cast_pow, hm, zero_add, one_mul] at he
    rw [he]
    exact IsSquare.sq _
  have he : (n : ZMod p) = q * (y : ZMod p) ^ 2 := by rw [hy]; push_cast; rfl
  have hy0 : (y : ZMod p) ≠ 0 := by
    intro hy0
    exact hn (by rw [he, hy0]; simp)
  apply h.nonsq
  rw [he] at hs
  simpa [hy0] using hs.div (IsSquare.sq (y : ZMod p))

/-- The two surviving shapes are the descending one and the desired pair. -/
theorem location (h : Pair p q) (mn : n ≤ m) (co : Nat.Coprime m n)
    (par : m % 2 ≠ n % 2) (r : CongLocal.Corners m n a b c d)
    (prod : a * b * c * d = p * q) :
    (a = 1 ∧ b = p * q ∧ c = 1 ∧ d = 1) ∨
    (a = 1 ∧ b = 1 ∧ c = p ∧ d = q) := by
  have hp := h.p8
  have hq := h.q8
  have hn : p * q % 8 = 7 := by rw [Nat.mul_mod, hp, hq]
  obtain ⟨hm, hn', hc, hd⟩ := parity mn par r
  rw [mul_assoc (a * b)] at prod
  rcases split_product h prod with ⟨hab, hcd⟩ | ⟨hab, hcd⟩ | ⟨hab, hcd⟩ | ⟨hab, hcd⟩
  · obtain ⟨rfl, rfl⟩ := one_pair hab
    rcases split_product h hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact False.elim (CongLocal.last_place mn co r q h.qp h.q8
        (.inr (.inr ⟨dvd_mul_left .., rfl, rfl, rfl⟩)))
    · exact .inr ⟨rfl, rfl, rfl, rfl⟩
    · omega
    · omega
  · rcases prime_pair h.pp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases prime_pair h.qp hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  · rcases prime_pair h.qp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases prime_pair h.pp hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  · obtain ⟨rfl, rfl⟩ := one_pair hcd
    rcases split_product h hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl ⟨rfl, rfl, rfl, rfl⟩
    · exact False.elim (not_cross h co r)
    · omega
    · omega

end HqqTwin.TwinDown
end

section
/-! From a rational quartic point to the simultaneous Pell equations.
Clear denominators on the quartic first. The auxiliary square on either
side of the area identity lets the descent start without a divisibility
condition on the denominator of v. -/

namespace HqqTwin
namespace TwinDown

variable {p q : ℕ}

private def Triangle (N C : ℕ) : Prop :=
  ∃ A B U V : ℕ, 0 < A ∧ 0 < B ∧ 0 < C ∧ 0 < U ∧ 0 < V ∧
    A ^ 2 + B ^ 2 = C ^ 2 ∧ A * B * U ^ 2 = 2 * N * V ^ 2

/-- The normalized triangle has legs 1-u⁴ and 2u². Its area is pq(uv)². -/
private theorem start (h : Pair p q) (hQ : Quartic p q) :
    ∃ C, Triangle (p * q) C := by
  obtain ⟨u, v, hu, hv, e⟩ := hQ
  let A : ℤ := (u.den : ℤ) ^ 4 - u.num ^ 4
  let B : ℤ := 2 * (u.den : ℤ) ^ 2 * u.num ^ 2
  let C : ℤ := (u.den : ℤ) ^ 4 + u.num ^ 4
  let V : ℤ := (u.den : ℤ) ^ 3 * u.num * v.num
  have trig : A.natAbs ^ 2 + B.natAbs ^ 2 = C.natAbs ^ 2 := by
    apply Nat.cast_injective (R := ℤ)
    rw [Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow,
      Int.natAbs_pow_two, Int.natAbs_pow_two, Int.natAbs_pow_two]
    unfold A B C
    ring
  have area : A * B * (v.den : ℤ) ^ 2 = 2 * ((p * q : ℕ) : ℤ) * V ^ 2 := by
    apply Int.cast_injective (α := ℚ)
    unfold A B V
    push_cast
    rw [← Rat.mul_den_eq_num u, ← Rat.mul_den_eq_num v]
    linear_combination 2 * (u.den : ℚ) ^ 8 * u ^ 2 * (v.den : ℚ) ^ 2 * e
  have area' : A.natAbs * B.natAbs * v.den ^ 2 = 2 * (p * q) * V.natAbs ^ 2 := by
    simpa [Int.natAbs_mul] using congrArg Int.natAbs area
  have posV : 0 < V.natAbs := Int.natAbs_pos.mpr
    (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr u.den_ne_zero))
      (Rat.num_ne_zero.mpr hu)) (Rat.num_ne_zero.mpr hv))
  have pos : 0 < A.natAbs * B.natAbs := by
    have hp := h.pp.pos
    have hq := h.qp.pos
    apply Nat.pos_of_mul_pos_right (b := v.den ^ 2)
    rw [area']
    positivity
  have posA := Nat.pos_of_mul_pos_right pos
  have posB := Nat.pos_of_mul_pos_left pos
  have posC : 0 < C.natAbs := by
    have hc : 0 < C.natAbs ^ 2 := by rw [← trig]; positivity
    exact Nat.pos_of_ne_zero (fun ez => by simp [ez] at hc)
  exact ⟨_, _, _, _, _, posA, posB, posC, v.den_pos, posV, trig, area'⟩

/-- In the exceptional distribution, z+t and z-t are shorter triangle legs. -/
private theorem smaller {N C m n x y z t : ℕ}
    (hn : 0 < n) (hm : n < m) (bound : m ^ 2 + n ^ 2 ≤ C)
    (hx : m = x ^ 2) (hy : n = N * y ^ 2)
    (hz : m + n = z ^ 2) (ht : m - n = t ^ 2) :
    ∃ C' < C, Triangle N C' := by
  have hx0 : 0 < x := Nat.pos_of_ne_zero (by
    intro e
    simp [e] at hx
    omega)
  have hy0 : 0 < y := Nat.pos_of_ne_zero (by
    intro e
    simp [e] at hy
    omega)
  have htz : t < z := by
    have hsq : t ^ 2 < z ^ 2 := by omega
    exact lt_of_not_ge (fun h => hsq.not_ge (Nat.pow_le_pow_left h 2))
  have hlt : 2 * x < C := by
    have hxm : x ≤ m := by rw [hx]; exact Nat.le_self_pow (by decide) _
    have hmm : 2 * m ≤ m ^ 2 := by nlinarith [show 2 ≤ m by omega]
    have hnn : 0 < n ^ 2 := by positivity
    omega
  refine ⟨2 * x, hlt, z + t, z - t, 1, y, by omega, by omega, by positivity,
    by decide, hy0, ?_, ?_⟩
  · have hsum : z ^ 2 + t ^ 2 = 2 * x ^ 2 := by omega
    have he : (z : ℤ) ^ 2 + (t : ℤ) ^ 2 = 2 * (x : ℤ) ^ 2 := by exact_mod_cast hsum
    apply Nat.cast_injective (R := ℤ)
    push_cast [Nat.cast_sub htz.le]
    linear_combination 2 * he
  · have hdiff : z ^ 2 = t ^ 2 + 2 * (N * y ^ 2) := by omega
    have he : (z : ℤ) ^ 2 = (t : ℤ) ^ 2 + 2 * ((N : ℤ) * (y : ℤ) ^ 2) := by
      exact_mod_cast hdiff
    apply Nat.cast_injective (R := ℤ)
    push_cast [Nat.cast_sub htz.le]
    linear_combination he

private theorem finish {x y z t : ℕ} (hy : 0 < y) (ht : 0 < t)
    (hs : x ^ 2 + y ^ 2 = p * z ^ 2) (hd : x ^ 2 = y ^ 2 + q * t ^ 2) :
    Joint p q := by
  have hs' : (x : ℚ) ^ 2 + (y : ℚ) ^ 2 = (p : ℚ) * (z : ℚ) ^ 2 := by exact_mod_cast hs
  have hd' : (x : ℚ) ^ 2 = (y : ℚ) ^ 2 + (q : ℚ) * (t : ℚ) ^ 2 := by exact_mod_cast hd
  have hy' : (y : ℚ) ≠ 0 := by positivity
  refine ⟨(x : ℚ) / y, (z : ℚ) / y, (t : ℚ) / y, by positivity, ?_, ?_⟩
  · field_simp
    linear_combination hs'
  · field_simp
    linear_combination hd'

theorem descend (h : Pair p q) (hQ : Quartic p q) : Joint p q := by
  classical
  have htri := start h hQ
  let C := Nat.find htri
  obtain ⟨A, B, U, V, hA, hB, hC, hU, hV, hpy, harea⟩ :=
    (show Triangle (p * q) C from Nat.find_spec htri)
  obtain ⟨m, n, w, hn, hm, co, par, sz, hw, he⟩ :=
    CongNormal.regular (p * q) A B C U V hA hB hC hU hV hpy harea
  obtain ⟨a,b,c,d,x,y,z,t,prod,hx,hy,hz,ht⟩ :=
    CongSplit.split_four (p * q) m n w V (squarefree h) hn hm co par hw hV he
  have r : CongLocal.Corners m n a b c d := ⟨x,y,z,t,hx,hy,hz,ht⟩
  rcases location h hm.le co par r prod with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
  · rw [one_mul] at hx hz ht
    obtain ⟨C', hlt, hs⟩ := smaller hn hm sz hx hy hz ht
    exact False.elim (Nat.find_min htri hlt hs)
  · rw [one_mul] at hx hy
    have hy0 : 0 < y := Nat.pos_of_ne_zero (by
      intro e
      simp [e] at hy
      omega)
    have ht0 : 0 < t := Nat.pos_of_ne_zero (by
      intro e
      simp [e] at ht
      omega)
    exact finish (x := x) (z := z) hy0 ht0 (by omega) (by omega)

end TwinDown

theorem joint_of_quartic {p q : ℕ} (h : Pair p q) (hQ : Quartic p q) : Joint p q :=
  TwinDown.descend h hQ

end HqqTwin
end
