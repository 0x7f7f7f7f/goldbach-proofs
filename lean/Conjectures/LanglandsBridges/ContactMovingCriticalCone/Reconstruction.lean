import Mathlib
import Conjectures.LanglandsBridges.ContactMovingCriticalCone.Quadratic

/- Recovering parameters from the reduced coefficients using Frobenius. -/

noncomputable section
namespace MovingContact.XCalc

variable {k : Type} [Field k]

variable [CharP k 2]

lemma square_eq {x y : k} (h : x*x = y*y) : x = y := by
  rw [← sq, ← sq, sq_eq_sq_iff_eq_or_eq_neg, CharTwo.neg_eq, or_self] at h
  exact h

lemma scalars [IsAlgClosed k] (l t u m n d a b : k)
    (hm : l*u = m*m) (hn : u*t = n*n) (hd : l*t = d*d)
    (ha : l*a = b*d) (hb : b*t = d*a) :
    ∃ p q x : k, p^2 = l ∧ q^2 = t ∧ x^2 = u ∧ x*p = m ∧ x*q = n ∧ p*q = d ∧ p*a+q*b = 0 := by
  obtain ⟨p,hp⟩ := IsAlgClosed.exists_pow_nat_eq l (by decide : 0 < 2)
  obtain ⟨q,hq⟩ := IsAlgClosed.exists_pow_nat_eq t (by decide : 0 < 2)
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq u (by decide : 0 < 2)
  refine ⟨p,q,x,hp,hq,hx,square_eq ?_,square_eq ?_,square_eq ?_,?_⟩
  · rw [← sq, mul_pow, hx, hp, mul_comm, hm]
  · rw [← sq, mul_pow, hx, hq, hn]
  · rw [← sq, mul_pow, hp, hq, hd]
  · rw [CharTwo.add_eq_zero]
    apply square_eq
    rw [← sq, ← sq, mul_pow, mul_pow, hp, hq]
    calc
      l*a^2 = (l*a)*a := by ring
      _ = b*(d*a) := by rw [ha,mul_assoc]
      _ = t*b^2 := by rw [← hb]; ring


set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
lemma short7 (v : Fin 24 → k)
    (h3 : v 3 = 0) (h4 : v 4 = 0) (h6 : v 6 = 0) (h7 : v 7 = 0) (h8 : v 8 = 0) (h9 : v 9 = 0) (h10 : v 10 = 0) (h11 : v 11 = 0) (h12 : v 12 = 0) (h15 : v 15 = 0) (h16 : v 16 = 0) (h19 : v 19 = 0) (h20 : v 20 = 0)
    (h14 : v 14 = v 13) :
    full7 v = v 0 • E (-θe false) + v 1 • E (A false - θe false) +
      v 2 • (E (u false - θe false) + E (MovingContact.v false - θe false)) + v 13 • H (θe false) +
      v 5 • E (-η false) + v 17 • E (A false) +
      v 18 • (E (u false) + E (MovingContact.v false)) + v 21 • E (θe false) := by
  have he : rootsPart (val7 v) supp7 =
      v 0 • E (-θe false) +
      v 1 • E (A false - θe false) +
      v 2 • E (u false - θe false) +
      v 2 • E (MovingContact.v false - θe false) +
      v 5 • E (-η false) +
      v 17 • E (A false) +
      v 18 • E (u false) +
      v 18 • E (MovingContact.v false) +
      v 21 • E (θe false) := by
    simp only [supp7, rootsPart,
      show val7 v (-42323210) = v 0 from rfl,
      show val7 v (-42313210) = v 1 from rfl,
      show val7 v (-32212210) = v 2 from rfl,
      show val7 v (-31213210) = v 2 from rfl,
      show val7 v (-32212100) = v 3 from rfl,
      show val7 v (-31212110) = v 3 from rfl,
      show val7 v (-21212210) = v 3 from rfl,
      show val7 v (-21211100) = v 4 from rfl,
      show val7 v (-21112100) = v 4 from rfl,
      show val7 v (-21111110) = v 4 from rfl,
      show val7 v (-21102210) = v 5 from rfl,
      show val7 v (-21102100) = v 6 from rfl,
      show val7 v (-21101110) = v 6 from rfl,
      show val7 v (-21101000) = v 7 + v 8 from rfl,
      show val7 v (-11101100) = v 7 + v 8 from rfl,
      show val7 v (-11001110) = v 7 from rfl,
      show val7 v (-10101110) = v 8 from rfl,
      show val7 v (-11001100) = v 9 from rfl,
      show val7 v (-10101100) = v 9 from rfl,
      show val7 v (-10001110) = v 9 from rfl,
      show val7 v (-11001000) = v 10 from rfl,
      show val7 v (-10101000) = v 10 from rfl,
      show val7 v (-10001100) = v 10 from rfl,
      show val7 v (-1110) = v 10 from rfl,
      show val7 v (-11000000) = v 11 from rfl,
      show val7 v (-10100000) = v 11 from rfl,
      show val7 v (-10001000) = v 11 from rfl,
      show val7 v (-1100) = v 11 from rfl,
      show val7 v (-110) = v 11 from rfl,
      show val7 v (-10000000) = v 12 from rfl,
      show val7 v (-1000000) = v 12 from rfl,
      show val7 v (-100000) = v 12 from rfl,
      show val7 v (-1000) = v 12 from rfl,
      show val7 v (-100) = v 12 from rfl,
      show val7 v (-10) = v 12 from rfl,
      show val7 v 10101000 = v 15 from rfl,
      show val7 v 11001000 = v 15 from rfl,
      show val7 v 11100000 = v 15 from rfl,
      show val7 v 10101110 = v 16 from rfl,
      show val7 v 11001110 = v 16 from rfl,
      show val7 v 11101100 = v 16 from rfl,
      show val7 v 21101000 = v 16 from rfl,
      show val7 v 10000 = v 17 from rfl,
      show val7 v 10111000 = v 18 from rfl,
      show val7 v 11110000 = v 18 from rfl,
      show val7 v 10111110 = v 19 from rfl,
      show val7 v 11111100 = v 19 from rfl,
      show val7 v 21111000 = v 19 from rfl,
      show val7 v 21112110 = v 20 from rfl,
      show val7 v 21211110 = v 20 from rfl,
      show val7 v 21212100 = v 20 from rfl,
      show val7 v 42323210 = v 21 from rfl]
    simp only [h3, h4, h6, h7, h8, h9, h10, h11, h12, h15, h16, h19, h20, zero_smul, zero_add, add_zero,
    show unpack (-42323210) = -θe false by decide +kernel,
    show unpack (-42313210) = A false - θe false by decide +kernel,
    show unpack (-32212210) = u false - θe false by decide +kernel,
    show unpack (-31213210) = MovingContact.v false - θe false by decide +kernel,
    show unpack (-21102210) = -η false by decide +kernel,
    show unpack 10000 = A false by decide +kernel,
    show unpack 10111000 = u false by decide +kernel,
    show unpack 11110000 = MovingContact.v false by decide +kernel,
    show unpack 42323210 = θe false by decide +kernel, add_assoc]
  rw [full7, he, h14, ← smul_add, show (H H₇ + H H₇' : M k) = H (θe false) from cart7_eq, smul_add, smul_add]
  abel


omit [CharP k 2] in
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
lemma short8 (v : Fin 24 → k)
    (h3 : v 3 = 0) (h4 : v 4 = 0) (h6 : v 6 = 0) (h7 : v 7 = 0) (h8 : v 8 = 0) (h9 : v 9 = 0) (h10 : v 10 = 0) (h11 : v 11 = 0) (h12 : v 12 = 0) (h13 : v 13 = 0) (h14 : v 14 = 0) (h16 : v 16 = 0) (h17 : v 17 = 0) (h18 : v 18 = 0) (h21 : v 21 = 0) (h22 : v 22 = 0) :
    full8 v = v 0 • E (-θe true) + v 1 • E (A true - θe true) +
      v 2 • (E (u true - θe true) + E (MovingContact.v true - θe true)) + v 15 • H (θe true) +
      v 5 • E (-η true) + v 19 • E (A true) +
      v 20 • (E (u true) + E (MovingContact.v true)) + v 23 • E (θe true) := by
  have he : rootsPart (val8 v) supp8 =
      v 0 • E (-θe true) +
      v 1 • E (A true - θe true) +
      v 2 • E (u true - θe true) +
      v 2 • E (MovingContact.v true - θe true) +
      v 5 • E (-η true) +
      v 19 • E (A true) +
      v 20 • E (u true) +
      v 20 • E (MovingContact.v true) +
      v 23 • E (θe true) := by
    simp only [supp8, rootsPart,
      show val8 v (-63425432) = v 0 from rfl,
      show val8 v (-63425431) = v 1 from rfl,
      show val8 v (-53324321) = v 2 from rfl,
      show val8 v (-52424321) = v 2 from rfl,
      show val8 v (-42323221) = v 3 from rfl,
      show val8 v (-42313321) = v 3 from rfl,
      show val8 v (-42214321) = v 3 from rfl,
      show val8 v (-32212211) = v 4 from rfl,
      show val8 v (-31213211) = v 4 from rfl,
      show val8 v (-31212221) = v 4 from rfl,
      show val8 v (-42323210) = v 5 from rfl,
      show val8 v (-32212210) = v 6 from rfl,
      show val8 v (-31213210) = v 6 from rfl,
      show val8 v (-32212100) = v 7 from rfl,
      show val8 v (-31212110) = v 7 from rfl,
      show val8 v (-21212210) = v 7 from rfl,
      show val8 v (-21211110) = v 8 from rfl,
      show val8 v (-21112110) = v 8 from rfl,
      show val8 v (-21102210) = v 8 from rfl,
      show val8 v (-21211100) = v 9 from rfl,
      show val8 v (-21112100) = v 9 from rfl,
      show val8 v (-21111110) = v 9 from rfl,
      show val8 v (-21211000) = v 10 from rfl,
      show val8 v (-21111100) = v 10 from rfl,
      show val8 v (-21102100) = v 10 from rfl,
      show val8 v (-21101110) = v 10 from rfl,
      show val8 v (-21101000) = v 11 from rfl,
      show val8 v (-11111000) = v 11 from rfl,
      show val8 v (-11101100) = v 11 from rfl,
      show val8 v (-11001110) = v 11 from rfl,
      show val8 v (-11110000) = v 12 from rfl,
      show val8 v (-11001100) = v 12 from rfl,
      show val8 v (-10111000) = v 12 from rfl,
      show val8 v (-10101100) = v 12 from rfl,
      show val8 v (-10001110) = v 12 from rfl,
      show val8 v (-11000000) = v 13 from rfl,
      show val8 v (-10100000) = v 13 from rfl,
      show val8 v (-10001000) = v 13 from rfl,
      show val8 v (-110000) = v 13 from rfl,
      show val8 v (-1100) = v 13 from rfl,
      show val8 v (-110) = v 13 from rfl,
      show val8 v (-10000000) = v 14 from rfl,
      show val8 v (-1000000) = v 14 from rfl,
      show val8 v (-100000) = v 14 from rfl,
      show val8 v (-10000) = v 14 from rfl,
      show val8 v (-1000) = v 14 from rfl,
      show val8 v (-100) = v 14 from rfl,
      show val8 v (-10) = v 14 from rfl,
      show val8 v 10101000 = v 16 from rfl,
      show val8 v 11001000 = v 16 from rfl,
      show val8 v 11100000 = v 16 from rfl,
      show val8 v 10101110 = v 17 from rfl,
      show val8 v 11001110 = v 17 from rfl,
      show val8 v 11101100 = v 17 from rfl,
      show val8 v 21101000 = v 17 from rfl,
      show val8 v 21102210 = v 18 from rfl,
      show val8 v 21112110 = v 18 from rfl,
      show val8 v 21211110 = v 18 from rfl,
      show val8 v 21212100 = v 18 from rfl,
      show val8 v 1 = v 19 from rfl,
      show val8 v 10101111 = v 20 from rfl,
      show val8 v 11001111 = v 20 from rfl,
      show val8 v 21102211 = v 21 from rfl,
      show val8 v 21112111 = v 21 from rfl,
      show val8 v 21211111 = v 21 from rfl,
      show val8 v 31213221 = v 22 from rfl,
      show val8 v 32212221 = v 22 from rfl,
      show val8 v 32213211 = v 22 from rfl,
      show val8 v 63425432 = v 23 from rfl]
    simp only [h3, h4, h6, h7, h8, h9, h10, h11, h12, h13, h14, h16, h17, h18, h21, h22, zero_smul, zero_add, add_zero,
    show unpack (-63425432) = -θe true by decide +kernel,
    show unpack (-63425431) = A true - θe true by decide +kernel,
    show unpack (-53324321) = u true - θe true by decide +kernel,
    show unpack (-52424321) = MovingContact.v true - θe true by decide +kernel,
    show unpack (-42323210) = -η true by decide +kernel,
    show unpack 1 = A true by decide +kernel,
    show unpack 10101111 = u true by decide +kernel,
    show unpack 11001111 = MovingContact.v true by decide +kernel,
    show unpack 63425432 = θe true by decide +kernel, add_assoc]
  rw [full8, he, smul_add, smul_add]
  change _ + v 15 • H (θe true) = _
  abel

end MovingContact.XCalc
end
