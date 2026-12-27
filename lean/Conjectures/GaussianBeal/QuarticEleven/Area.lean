import Conjectures.GaussianBeal.QuarticEleven.AreaCube
import Conjectures.GaussianBeal.CubeLargePair.GBLineCore
import Conjectures.GaussianBeal.SeventeenThreeHigh.Core

-- Adapted to exponent eleven from rtchou67, GaussianBeal.QuarticSevenHigh.Area.

namespace Q11H
open GaussianBealOdd
open OAI.NumberTheory.Beal.Cyclic SeventeenThreeHighMaster

private lemma cop_mag {u v : ℤ} {w : G} (cp : IsCoprime ((u:G)*w) ((v:G)*w)) :
    Nat.Coprime u.natAbs v.natAbs := by
  apply Nat.coprime_of_dvd
  intro p hp pu pv
  have unit := cp.isUnit_of_dvd' (div_cast pu) (div_cast pv)
  have val : N (p:G)=1 := Zsqrtd.norm_eq_one_iff.mpr unit
  have sq : N (p:G)=p^2 := by simpa using int_norm p
  nlinarith [hp.two_le]

private lemma aligned {m n : ℤ} {x y : G} (h : (n:G)*x=(m:G)*y)
    (hn : n ≠ 0) : Parallel x y := by
  have hr : n*x.re=m*y.re := by simpa using congrArg Zsqrtd.re h
  have hi : n*x.im=m*y.im := by simpa using congrArg Zsqrtd.im h
  unfold Parallel
  apply mul_left_cancel₀ hn
  linear_combination y.im*hr - y.re*hi

private lemma getRoot {m n x v : ℕ} (hn : n ≠ 0) (hv : 0 < v)
    (h : n^2*v^11=3*m^2*x^2) : ∃ t : ℕ, v=3*t^2 := by
  have sq : IsSquare (3*v) := by
    rw [← Rat.isSquare_natCast_iff]
    refine ⟨(3*(m:ℚ)*x)/(n*(v:ℚ)^5),?_⟩
    push_cast
    have hq : (n:ℚ)^2*v^11=3*(m:ℚ)^2*x^2 := by exact_mod_cast h
    have hn' : (n:ℚ) ≠ 0 := by exact_mod_cast hn
    have hv' : (v:ℚ) ≠ 0 := by exact_mod_cast hv.ne'
    rw [← pow_two,div_pow,eq_div_iff (by positivity)]
    linear_combination 3*hq
  obtain ⟨z,hz⟩ := sq
  have hz' : 3 ∣ z*z := ⟨v,hz.symm⟩
  have hd : 3 ∣ z := (Nat.prime_three.dvd_mul.mp hz').elim id id
  obtain ⟨t,ht⟩ := hd
  refine ⟨t,?_⟩
  rw [ht] at hz
  nlinarith

private lemma integer {m n d e : ℤ} {r x v : ℕ}
    (hn : n ≠ 0) (hv : 0<v) (upper : (v^11)^2 < 2^194)
    (h : n^2*(d+e) = -3*m^2*e) (cop : Nat.Coprime e.natAbs (d+e).natAbs)
    (hd : d.natAbs = r^3) (he : e.natAbs = x^2) (hf : (d+e).natAbs=v^11) :
    False := by
  have hn' := sq_pos_of_ne_zero hn
  have hsum : (d+e).natAbs + e.natAbs=d.natAbs := by
    rcases le_total e 0 with h0|h0
    · have hge : 0 ≤ d+e := by
        apply nonneg_of_mul_nonneg_right _ hn'
        rw [h]
        exact mul_nonneg_of_nonpos_of_nonpos (by nlinarith [sq_nonneg m]) h0
      omega
    · have hle : d+e ≤ 0 := by
        apply nonpos_of_mul_nonpos_right _ hn'
        rw [h]
        exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg m]) h0
      omega
  have hmag := congrArg Int.natAbs h
  simp only [Int.natAbs_mul,Int.natAbs_pow,hf,he] at hmag
  obtain ⟨t,ht⟩ := getRoot (n:=n.natAbs) (m:=m.natAbs) (x:=x)
    (by omega) hv hmag
  have hle : t ≤ 12 := by
    by_contra! hi
    have hh : 3*13^2 ≤ v := by rw [ht]; nlinarith
    have hz := (Nat.pow_le_pow_left (Nat.pow_le_pow_left hh 11) 2).trans_lt upper
    exact (by decide : ¬ ((3*13^2)^11)^2 < (2:ℕ)^194) hz
  have hp : 0<t := by by_contra! ht'; rw [show t=0 by omega] at ht; norm_num at ht; omega
  rw [he,hf,ht] at cop
  have hco := cop.of_dvd_left (dvd_pow_self x (by decide : (2:ℕ) ≠ 0))
  apply no_cube (x:=x) (r:=r) (t:=t) (by simpa using hp) (by simpa using hle)
  · rw [Int.isCoprime_iff_nat_coprime]
    simpa [Int.natAbs_mul,Int.natAbs_pow] using hco
  · rw [hf,he,hd,ht,add_comm] at hsum
    exact_mod_cast hsum

set_option maxHeartbeats 1400000 in
theorem area {a b c : GaussianInt}
    (ha : 2 ≤ a.norm.natAbs) (hb : 2 ≤ b.norm.natAbs) (hc : 2 ≤ c.norm.natAbs)
    (ab : IsCoprime a b) (ac : IsCoprime a c) (bc : IsCoprime b c)
    (_Ub : b.norm.natAbs ^ 4 < 2 ^ 202)
    (Uc : c.norm.natAbs ^ 11 < 2 ^ 194)
    (_Lc : 1024 < c.norm.natAbs)
    (h : a^3 + b^4 = c^11) :
    ∀ (i : Qbar) (hi : i^2 = -1), ¬ ∃ q : ℚ,
      embG i hi (c^11) = -3*(q:Qbar)^2 * embG i hi (b^4) := by
  rintro i hi ⟨q,hq⟩
  let m := q.num
  let n : ℤ := q.den
  have hn : n ≠ 0 := by unfold n; exact_mod_cast q.den_ne_zero
  have f : (((n^2:ℤ):G))*c^11 = (((-3*m^2:ℤ):G))*b^4 := by
    by_contra he
    apply embG_ne_zero i hi (sub_ne_zero.mpr he)
    have num : (q:Qbar) = (m:Qbar)/(n:Qbar) := by
      unfold n m
      rw [Rat.cast_def,Int.cast_natCast]
    rw [map_sub,map_mul,map_mul,hq,num,map_intCast,map_intCast]
    have hz : (n:Qbar) ≠ 0 := by exact_mod_cast hn
    push_cast
    field_simp
    ring
  have ss : Solution a b c 3 4 11 := ⟨ha,hb,hc,le_rfl,by decide,by decide,ab,ac,bc,h⟩
  have par : Parallel (a^3) (b^4) := by
    apply aligned (m:=-3*m^2-n^2) (n:=n^2) _ (pow_ne_zero _ hn)
    rw [← h,mul_add] at f
    rw [Int.cast_sub,sub_mul]
    exact eq_sub_of_add_eq f
  obtain ⟨w,d,e,unit,g,j,k⟩ := line ss par
  obtain ⟨r,_,hr⟩ := odd_length ss.ha (by decide : Odd 3) (length_eq g unit)
  obtain ⟨v,hv,hv'⟩ := odd_length ss.hc (by decide : Odd 11) (length_eq k unit)
  have hx : e.natAbs = (N b)^2 := by
    have eh := length_eq j unit
    apply (pow_left_inj₀ (by omega) (by omega) (by decide : (2:ℕ) ≠ 0)).mp
    rw [← eh,← pow_mul] <;> norm_num
  have cop : IsCoprime (b^4) (c^11) := bc.pow_left.pow_right
  rw [j,k] at cop
  have hw : w ≠ 0 := by rintro rfl; norm_num [N] at unit
  rw [k,j,← mul_assoc,← mul_assoc _ _ w] at f
  have hg := mul_right_cancel₀ hw f
  have he : n^2*(d+e) = -3*m^2*e := by
    have hg' : ((n^2*(d+e):ℤ):G) = ((-3*m^2*e:ℤ):G) := by
      rw [Int.cast_mul,Int.cast_mul (-3*m^2) e]
      exact hg
    exact Int.cast_injective hg'
  refine integer hn hv ?_ he (cop_mag cop) hr hx hv'
  rw [← hv',← length_eq k unit]
  exact Uc

end Q11H
