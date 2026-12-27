import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

namespace G4S

private theorem squareEven {z : GaussianInt} (he : 2 ∣ z.norm) :
    (2 : GaussianInt) ∣ z^2 := by
  have aux : ((2 : ℤ) : GaussianInt) ∣ z^2 := by
    rw [Zsqrtd.intCast_dvd, sq, Zsqrtd.re_mul, Zsqrtd.im_mul]
    rw [Zsqrtd.norm_def] at he
    constructor
    · obtain ⟨u, hu⟩ := he
      exact ⟨u - z.im*z.im, by linarith⟩
    · exact ⟨z.re*z.im, by ring⟩
  simpa using aux

private theorem remSq (z : ℤ) : z^2 % 4 = z % 2 := by
  have h : z = z % 2 + 2 * (z / 2) := by omega
  have h' : z^2 = (z % 2)^2 + 4*((z % 2)*(z / 2)+(z / 2)^2) := by
    conv => lhs; rw [h]
    ring
  have t : z % 2 = 0 ∨ z % 2 = 1 := by omega
  rw [h']
  rcases t with t|t <;> rw [t] <;> norm_num

private theorem realFourth (z : GaussianInt) :
    (z^4).re = z.norm^2 - 8*(z.re*z.im)^2 := by
  rw [show (4:ℕ) = 2*2 by decide, pow_mul]
  simp only [sq, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.norm_def]
  ring

theorem oddNorm {r : ℕ} {a b c : GaussianInt} (hr5 : 5 ≤ r)
    (hab : IsCoprime a b) (h : a^4+b^4=c^r) : ¬ 2 ∣ c.norm.natAbs := by
  intro hc
  have hn : 2 ∣ c.norm := by omega
  have ht : (4 : GaussianInt) ∣ a^4+b^4 := by
    rw [h, show (4 : GaussianInt) = 2^2 by ring]
    refine (pow_dvd_pow_of_dvd (squareEven hn) 2).trans ?_
    rw [← pow_mul]
    exact pow_dvd_pow c (by omega)
  have ht' : ((4 : ℤ) : GaussianInt) ∣ a^4+b^4 := by simpa using ht
  have hr := ((Zsqrtd.intCast_dvd _ _).mp ht').1
  rw [Zsqrtd.re_add, realFourth, realFourth] at hr
  have ha := remSq a.norm
  have hb := remSq b.norm
  have h2 : IsUnit (2 : GaussianInt) :=
    (show IsCoprime (a^2) (b^2) from hab.pow_left.pow_right).isUnit_of_dvd'
      (squareEven (by omega)) (squareEven (by omega))
  exact (by decide : (2:GaussianInt).norm ≠ 1)
    ((Zsqrtd.norm_eq_one_iff' (d := -1) (by decide) _).mpr h2)

private theorem unitFour (v : GaussianInt) (hv : IsUnit v) : v ^ 4 = 1 := by
  have hn := (Zsqrtd.norm_eq_one_iff' (d := -1) (by decide) v).mpr hv
  obtain ⟨x, y⟩ := v
  change x * x - (-1) * y * y = 1 at hn
  have hx : -1 ≤ x ∧ x ≤ 1 := by constructor <;> nlinarith [sq_nonneg y]
  have hy : -1 ≤ y ∧ y ≤ 1 := by constructor <;> nlinarith [sq_nonneg x]
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  interval_cases x <;> interval_cases y <;> first | decide | omega

private theorem toPower {r : ℕ} (ho : Odd r) {u v c : GaussianInt}
    (h : IsCoprime u v) (eq : u * v = c ^ r) : ∃ d : GaussianInt, u = d ^ r := by
  obtain ⟨x, w, hw⟩ := exists_associated_pow_of_mul_eq_pow' h eq
  refine ⟨x * (w : GaussianInt) ^ r, ?_⟩
  have hp : ((w : GaussianInt) ^ r) ^ r = w := by
    obtain ⟨n, rfl⟩ := ho
    rw [← pow_mul, show (2*n+1)*(2*n+1) = 4*(n*n+n)+1 by ring, pow_succ, pow_mul,
      unitFour _ w.isUnit, one_pow, one_mul]
  rw [mul_pow, hp, hw]

private theorem npow (z : GaussianInt) (r : ℕ) :
    (z^r).norm.natAbs = z.norm.natAbs^r := by
  have t : (z^r).norm = z.norm^r := map_pow Zsqrtd.normMonoidHom z r
  rw [t, Int.natAbs_pow]

theorem factor {r : ℕ} {a b c : GaussianInt} (hr : Nat.Prime r) (hr5 : 5 ≤ r)
    (hc : 2 ≤ c.norm.natAbs) (hab : IsCoprime a b) (h : a^4+b^4=c^r) :
    ∃ d e : GaussianInt, a^2 + (⟨0,1⟩ : GaussianInt)*b^2 = d^r ∧
      a^2 - (⟨0,1⟩ : GaussianInt)*b^2 = e^r ∧ IsCoprime d e ∧
      d.norm.natAbs % 2 = 1 ∧ d ≠ 0 ∧ e ≠ 0 := by
  let i : GaussianInt := ⟨0,1⟩
  let x := a^2 + i*b^2
  let y := a^2 - i*b^2
  have ho := oddNorm hr5 hab h
  have cop2 : IsCoprime c 2 := by
    obtain ⟨t, ht⟩ : Odd c.norm := ⟨c.norm / 2, by omega⟩
    refine ⟨star c, -(t : GaussianInt), ?_⟩
    rw [mul_comm (star c), ← Zsqrtd.norm_eq_mul_conj, ht]
    push_cast
    ring
  have hi : i^2 = -1 := by unfold i; decide
  have hm : x*y = c^r := by
    dsimp only [x,y]
    rw [← h, ← sq_sub_sq, mul_pow, hi]
    ring
  have cx : IsCoprime x 2 := by
    apply (show IsCoprime (c^r) 2 from cop2.pow_left).of_isCoprime_of_dvd_left
    exact ⟨y, hm.symm⟩
  have hiu : IsUnit i := IsUnit.of_pow_eq_one (show i^4 = 1 by unfold i; decide) (by decide)
  have xb : IsCoprime x (i*b^2) :=
    (isCoprime_mul_unit_left_right hiu _ _).mpr
      ((show IsCoprime (a^2) (b^2) from hab.pow_left.pow_right).add_mul_right_left i)
  have hcop : IsCoprime x y := by
    rw [show y = x*1 - (2 * (i*b^2)) by dsimp only [x,y]; ring]
    exact IsCoprime.mul_sub_left_right_iff.mpr (cx.mul_right xb)
  have ho' := hr.odd_iff.mpr (by omega)
  obtain ⟨d, hd⟩ := toPower ho' hcop hm
  obtain ⟨e, he⟩ := toPower ho' hcop.symm (by rw [mul_comm, hm] : y*x = c^r)
  rw [hd, he] at hm hcop
  have hc0 : c ≠ 0 := by
    intro h0
    simp [h0] at hc
  have hn : d^r*e^r ≠ 0 := by rw [hm]; exact pow_ne_zero r hc0
  have hde := (hcop.of_isCoprime_of_dvd_left (dvd_pow_self d hr.pos.ne')).of_isCoprime_of_dvd_right
    (dvd_pow_self e hr.pos.ne')
  refine ⟨d,e,hd,he,hde,?_,?_,?_⟩
  · have hoe : ¬ 2 ∣ c.norm.natAbs^r :=
      fun hv => ho (Nat.prime_two.dvd_of_dvd_pow hv)
    have hnorm := congrArg (fun z : GaussianInt => z.norm.natAbs) hm
    simp only [Zsqrtd.norm_mul, Int.natAbs_mul, npow] at hnorm
    have hdodd : ¬ 2 ∣ d.norm.natAbs := by
      intro hv
      apply hoe
      rw [← hnorm]
      exact dvd_mul_of_dvd_left (hv.trans (dvd_pow_self _ hr.pos.ne')) _
    omega
  · intro hz
    exact hn (by rw [hz, zero_pow hr.pos.ne', zero_mul])
  · intro hz
    exact hn (by rw [hz, zero_pow hr.pos.ne', mul_zero])

private theorem para (u v : GaussianInt) :
    (u+v).norm.natAbs + (u-v).norm.natAbs = 2*(u.norm.natAbs + v.norm.natAbs) := by
  have hp : (u+v).norm + (u-v).norm = 2 * (u.norm + v.norm) := by
    simp only [Zsqrtd.norm_def, Zsqrtd.re_add, Zsqrtd.im_add, Zsqrtd.re_sub, Zsqrtd.im_sub]
    ring
  have nn (x : GaussianInt) : 0 ≤ x.norm := Zsqrtd.norm_nonneg (by decide) _
  have nu := nn u
  have nv := nn v
  have np := nn (u+v)
  have nm := nn (u-v)
  omega

theorem bounds {r : ℕ} {a b d e : GaussianInt} {n : ℕ}
    (ha : a.norm.natAbs^4 < 2^(2*n)) (hb : b.norm.natAbs^4 < 2^(2*n))
    (hd : a^2 + (⟨0,1⟩ : GaussianInt)*b^2 = d^r)
    (he : a^2 - (⟨0,1⟩ : GaussianInt)*b^2 = e^r) :
    d.norm.natAbs^r < 2^(n+2) ∧ e.norm.natAbs^r < 2^(n+2) := by
  have half (m : ℕ) (hm : m^4 < 2^(2*n)) : m^2 < 2^n := by
    apply lt_of_not_ge
    intro h'
    have ht := Nat.pow_le_pow_left h' 2
    rw [← pow_mul, ← pow_mul, mul_comm n] at ht
    exact hm.not_ge ht
  have t := para (a^2) ((⟨0,1⟩ : GaussianInt)*b^2)
  rw [hd, he, Zsqrtd.norm_mul, Int.natAbs_mul,
    show (⟨0,1⟩ : GaussianInt).norm.natAbs = 1 by decide, one_mul,
    npow, npow, npow, npow] at t
  have ha' := half _ ha
  have hb' := half _ hb
  rw [pow_add]
  norm_num
  omega

end G4S
