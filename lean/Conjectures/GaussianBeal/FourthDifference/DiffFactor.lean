import Conjectures.GaussianBeal.FourthDifference.TwinBounds

namespace QuartDiff
open GaussianBealOdd Zsqrtd

variable {a b c x y u e : G} {p : ℕ}

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem sq_parity (x : ℤ) : x^2 % 2 = x % 2 := by
  rw [sq, Int.mul_emod]
  have h : x % 2 = 0 ∨ x % 2 = 1 := by omega
  rcases h with h|h <;> rw [h] <;> decide

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem even_ram {a : G} (ha : N a % 2 = 0) : ram ∣ a := by
  have he := N_cast a
  have h1 := sq_parity a.re
  have h2 := sq_parity a.im
  refine ⟨⟨(a.re+a.im)/2,(a.im-a.re)/2⟩, ?_⟩
  apply Zsqrtd.ext <;> simp [ram] <;> omega

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem ram_prime : Prime ram := by
  apply Irreducible.prime
  refine ⟨((nontrivial_iff _).mp (by decide : 2 ≤ N ram)).2, ?_⟩
  intro a b h
  have h2 : N a * N b = 2 := by rw [← N_mul,← h]; decide
  have hd : N a ∣ 2 := ⟨N b,h2.symm⟩
  rcases Nat.prime_two.eq_one_or_self_of_dvd _ hd with ht|ht
  · exact Or.inl (Zsqrtd.norm_eq_one_iff.mp ht)
  · rw [ht] at h2
    exact Or.inr (Zsqrtd.norm_eq_one_iff.mp (show N b = 1 by omega))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def J : G := ⟨0,1⟩

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem two_prod : (2:G) = (1-J)*ram := by decide
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem ram_two : ram ∣ (2:G) := ⟨1-J,by decide⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem two_ram : (2:G) ∣ ram^2 := ⟨J,by decide⟩

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem orient (cp : IsCoprime b c) :
    ∃ t : G, IsCoprime t c ∧ N t=N b ∧ t^4=b^4 ∧ ¬(2:G) ∣ c+t := by
  by_cases hd : (2:G) ∣ c+b
  · refine ⟨J*b,IsCoprime.mul_left ⟨-J,0,by rw [zero_mul,add_zero]; decide⟩ cp,
      by rw [N_mul,show N J=1 by decide,one_mul],
      by rw [mul_pow,show J^4=1 by decide,one_mul],?_⟩
    intro he
    have ht : (2:G) ∣ (1-J)*b := by
      rw [show (1-J)*b = c+b-(c+J*b) by ring]
      exact dvd_sub hd he
    rw [two_prod] at ht
    have hb : ram ∣ b := (mul_dvd_mul_iff_left (by decide : (1-J:G) ≠ 0)).mp ht
    have hc : ram ∣ c := (dvd_add_left hb).mp (ram_two.trans hd)
    exact ram_prime.not_isUnit (cp.isUnit_of_dvd' hb hc)
  exact ⟨b,cp,rfl,rfl,hd⟩

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem one_factor (cp : IsCoprime b c) (odd : Odd p) (pos : 0 < p)
    (eq : a^p+b^4=c^4) (hu : c+b=e*u) (eu : e ∣ 2) (h : ¬ram ∣ u) :
    ∃ x : G, N x % 2 = 1 ∧ c+b=e*x^p := by
  have c2 : IsCoprime u (2:G) :=
    ((ram_prime.coprime_iff_not_dvd.mpr h).symm.pow_right).of_isCoprime_of_dvd_right two_ram
  have cb : IsCoprime u b := by
    have cs : IsCoprime (c+b) b := by simpa using cp.symm.add_mul_left_left 1
    exact cs.of_isCoprime_of_dvd_left ⟨e,by rw [hu,mul_comm]⟩
  have ct : IsCoprime u (c-b) := by
    rw [show c-b = -(2*b)+u*e by linear_combination hu]
    exact (c2.mul_right cb).neg_right.add_mul_left_right e
  have cw : IsCoprime u (c^2+b^2) := by
    rw [show c^2+b^2=2*b^2+u*(e*(c-b)) by linear_combination (c-b)*hu]
    exact (c2.mul_right cb.pow_right).add_mul_left_right _
  have cf := ((c2.of_isCoprime_of_dvd_right eu).mul_right ct).mul_right cw
  obtain ⟨x,hx⟩ := Twin.extract (c:=a) odd cf (by
    rw [show u*(e*(c-b)*(c^2+b^2))= (e*u)*(c-b)*(c^2+b^2) by ring,←hu]
    linear_combination -eq)
  refine ⟨x,?_,by rw [hu,hx]⟩
  by_contra hn
  apply h
  rw [hx]
  exact dvd_pow (even_ram (by omega : N x % 2 = 0)) pos.ne'

open scoped Classical

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem reduced (cp : IsCoprime b c) (odd : Odd p) (pos : 0 < p)
    (eq : a^p+b^4=c^4) (hn : ¬(2:G) ∣ c+b) (ee : e = if ram ∣ c+b then ram else 1) :
    ∃ x : G, N x % 2 = 1 ∧ c+b=e*x^p := by
  classical
  by_cases hr : ram ∣ c+b
  · rw [ite_eq_left hr] at ee
    subst e
    obtain ⟨u,hu⟩ := hr
    apply one_factor cp odd pos eq hu ram_two
    intro h
    apply hn
    rw [hu]
    exact two_ram.trans (by rw [sq];exact mul_dvd_mul (dvd_refl _) h)
  · rw [ite_eq_right hr] at ee
    subst e
    exact one_factor cp odd pos eq (one_mul _).symm (one_dvd _) hr

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem both (cp : IsCoprime b c) (odd : Odd p) (pos : 0 < p)
    (eq : a^p+b^4=c^4) (hn : ¬(2:G) ∣ c+b) :
    ∃ e x y : G, (e=1 ∨ e=ram) ∧ N x % 2 = 1 ∧ N y % 2 = 1 ∧
      c+b=e*x^p ∧ c-b=e*y^p := by
  classical
  have step : c+b = c + -b + 2*b := by ring
  have hs : ¬(2:G) ∣ c + -b := fun hs => hn (step.symm ▸ dvd_add hs (dvd_mul_right (2:G) b))
  have hh : ram ∣ c+b ↔ ram ∣ c + -b := by
    rw [step,dvd_add_left (dvd_mul_of_dvd_left ram_two b)]
  let d : G := if ram ∣ c+b then ram else 1
  obtain ⟨x,ox,hx⟩ := reduced (e:=d) cp odd pos eq hn rfl
  obtain ⟨y,oy,hy⟩ := reduced (e:=d) cp.neg_left odd pos
    (by linear_combination eq : a^p+(-b)^4=c^4) hs (by simp only [d,hh])
  exact ⟨d,x,y,by unfold d; split <;> simp,ox,oy,hx,by rw [sub_eq_add_neg,hy]⟩

end QuartDiff
