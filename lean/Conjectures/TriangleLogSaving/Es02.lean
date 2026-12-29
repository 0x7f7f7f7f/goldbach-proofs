import Mathlib

/- Three disjoint twelve-cycles, the alternate matching and a certificate of uniqueness. -/

namespace Twelve
open Finset
abbrev E := (ℕ × ℕ) × (ℕ × ℕ)
abbrev Side := ℕ × Finset ℕ
abbrev Cycle := Fin 12 → E
def sides (r : Cycle) := univ.image r
def ev (j : Fin 6) : Fin 12 := ⟨2*j.val,by omega⟩
noncomputable section
open Finset Real
def N : ℕ := 50000000000000002
def L : ℝ := 1 + Real.log N
def margin := ⌊(N:ℝ)/L^12⌋₊
def J := Icc 1 N
def pool := ((J ×ˢ J) ×ˢ (J ×ˢ J)).filter fun e =>
  let a := e.1.1
  let b := e.1.2
  let p := e.2.1
  let q := e.2.2
  a*p+b*q = N ∧ p ≠ q ∧ p.Prime ∧ q.Prime ∧ N < p^2 ∧ N < q^2 ∧
  margin < a*p ∧ a*p+margin < N ∧ N < a^4 ∧ b^3 ≤ N ∧
  (a:ℝ)*Real.exp (L^(3/50:ℝ)) < b
def c (a : ℕ) := -(∑ d ∈ (Icc 1 a).filter (fun d => d ∣ a ∧ d^16 ≤ N),
    (ArithmeticFunction.moebius d : ℝ))
def sig (u : ℕ) := (Icc 1 N).filter fun d => d^16 ≤ N ∧ d ∣ u
def sr (e : E) := (e.2.1, sig e.1.1)
def sc (e : E) := (e.2.2, sig e.1.2)
def pos (x : ℕ) := c x = 1 ∧ ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ sig x = {1,u,v}
def neg (x : ℕ) := c x = -1 ∧ sig x = {1}
def ok (e : E) := e ∈ pool ∧ Odd e.1.1 ∧ Odd e.1.2 ∧
    (pos e.1.1 ∨ neg e.1.1) ∧ (pos e.1.2 ∨ neg e.1.2)
def x (e : E) := c e.1.1
def y (e : E) := c e.1.2

lemma growth : margin = 0 ∧ Real.exp (L^(3/50:ℝ)) < 4 := by
  have p : (0:ℝ) < N := by norm_num [N]
  have el : (27:ℝ)/10 < exp 1 := by linarith [Real.exp_one_gt_d9]
  have eu : exp 1 < (28:ℝ)/10 := by linarith [Real.exp_one_lt_d9]
  have low : 32 ≤ L := by
    have l : 31 ≤ Real.log N := by
      rw [Real.le_log_iff_exp_le p]
      have he : exp 31 = (exp 1)^31 := by simpa using Real.exp_nat_mul 1 31
      rw [he]
      exact (pow_le_pow_left₀ (exp_pos _).le eu.le 31).trans (by norm_num [N])
    unfold L
    linarith
  have hi : L ≤ 41 := by
    have l : Real.log N ≤ 40 := by
      rw [Real.log_le_iff_le_exp p]
      have he : exp 40 = (exp 1)^40 := by simpa using Real.exp_nat_mul 1 40
      rw [he]
      exact le_trans (by norm_num [N]) (pow_le_pow_left₀ (by norm_num) el.le 40)
    unfold L
    linarith
  constructor
  · apply Nat.floor_eq_zero.mpr
    rw [div_lt_iff₀ (by positivity),one_mul]
    exact lt_of_lt_of_le (by norm_num [N]) (pow_le_pow_left₀ (by norm_num) low 12)
  · have four : exp 4 = exp 1 ^ 4 := by simpa using Real.exp_nat_mul 1 4
    have ll : Real.log L ≤ 4 := by
      rw [Real.log_le_iff_le_exp (by linarith),four]
      exact hi.trans (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) el.le 4))
    have v : L^(3/50:ℝ) < 4/3 := by
      rw [Real.rpow_def_of_pos (by linarith : 0 < L)]
      have e := Real.add_one_le_exp (-(Real.log L*(3/50)))
      rw [Real.exp_neg] at e
      have m := (le_inv_comm₀ (by norm_num : (0:ℝ) < 19/25) (exp_pos (Real.log L*(3/50)))).mp
        (by linarith)
      linarith
    refine (exp_lt_exp.mpr v).trans ?_
    have he : exp (4/3) ^ 3 = exp 4 := by rw [← Real.exp_nat_mul]; norm_num
    have b : exp (4/3) ^ 3 < (4:ℝ)^3 := by
      rw [he,four]
      exact lt_of_le_of_lt (pow_le_pow_left₀ (exp_pos _).le eu.le 4) (by norm_num)
    by_contra! h
    exact b.not_ge (pow_le_pow_left₀ (by norm_num) h 3)

def labs (a : ℕ) := (Icc 1 11).filter fun d => d ∣ a
lemma sig_small (a : ℕ) : sig a = labs a := by
  ext i
  simp only [sig,labs,mem_filter,mem_Icc]
  have p : 11^16 ≤ N := by decide
  have q : N < 12^16 := by decide
  constructor
  · rintro ⟨⟨lo,_⟩,hi,div⟩
    refine ⟨⟨lo,?_⟩,div⟩
    by_contra! h
    exact q.not_ge ((Nat.pow_le_pow_left h 16).trans hi)
  · rintro ⟨⟨lo,hi⟩,div⟩
    exact ⟨⟨lo,hi.trans (by decide)⟩,(Nat.pow_le_pow_left hi 16).trans p,div⟩

lemma coeff (a : ℕ) (ha : 1 ≤ a) (hb : a ≤ N) :
    c a = -∑ d ∈ sig a, (ArithmeticFunction.moebius d : ℝ) := by
  have e : ((Icc 1 a).filter (fun d => d ∣ a ∧ d^16 ≤ N)) = sig a := by
    ext d
    simp only [sig,mem_filter,mem_Icc]
    exact ⟨fun h => ⟨⟨h.1.1,h.1.2.trans hb⟩,h.2.2,h.2.1⟩,
      fun h => ⟨⟨h.1.1,Nat.le_of_dvd ha h.2.2⟩,h.2.2,h.2.1⟩⟩
  unfold c
  rw [e]

lemma certpos (a u v : ℕ) (ha : 1 ≤ a) (hb : a ≤ N)
    (hu : u.Prime) (hv : v.Prime) (lt : u < v) (e : labs a = {1,u,v}) : pos a := by
  rw [← sig_small] at e
  refine ⟨?_,u,v,hu,hv,lt,e⟩
  rw [coeff a ha hb,e]
  simp [hu.one_lt.ne,hv.one_lt.ne,lt.ne,ArithmeticFunction.moebius_apply_prime hu,
    ArithmeticFunction.moebius_apply_prime hv]
  <;> norm_num

lemma certneg (a : ℕ) (ha : 1 ≤ a) (hb : a ≤ N) (e : labs a = {1}) : neg a := by
  rw [← sig_small] at e
  refine ⟨?_,e⟩
  simp [coeff a ha hb,e]
end
end Twelve

namespace Twelve
namespace Cert

def valPow (p a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | m+1, n => Nat.mod ((valPow p a m (n / 2)) ^ 2 * a ^ (Nat.mod n 2)) p

lemma value (p a m n : ℕ) (h : n < 2^m) :
    (valPow p a m n : ZMod p) = (a : ZMod p) ^ n := by
  induction m generalizing n with
  | zero =>
    have : n = 0 := by simpa using h
    simp [valPow,this]
  | succ m ih =>
    have hh (a : ℕ) : (Nat.mod a p : ZMod p) = a := ZMod.natCast_mod a p
    rw [valPow, hh, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
      ih _ (by rw [pow_succ] at h; omega),← pow_mul, ← pow_add]
    congr 1
    exact (congrArg (fun z => z + Nat.mod n 2) (Nat.mul_comm (n/2) 2)).trans (Nat.div_add_mod n 2)

def Good (p a m : ℕ) : Prop :=
  ∀ q : ℕ, q.Prime → q ∣ m → (a : ZMod p)^((p-1)/q) ≠ 1

lemma nil {p a : ℕ} : Good p a 1 := by
  intro q h d
  exact (h.not_dvd_one d).elim

lemma step {p a q m : ℕ} (hp : 1 < p) (size : p < 2^42) (hq : Nat.Prime q)
    (test : (valPow p a 42 ((p-1)/q) == 1) = false)
    (tail : Good p a m) :
    Good p a (q*m) := by
  intro r hr d
  rcases hr.dvd_mul.mp d with e|e
  · have := (Nat.prime_dvd_prime_iff_eq hr hq).mp e
    subst r
    rw [← value _ _ 42 _ (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))]
    intro he
    have lt : valPow p a 42 ((p-1)/q) < p := by
      rw [show 42 = 41+1 by rfl,valPow]
      exact Nat.mod_lt _ (by omega)
    rw [← Nat.cast_one (R := ZMod p), ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt lt,
      Nat.mod_eq_of_lt hp] at he
    simp [he] at test
  · exact tail r hr e

lemma check (p a m : ℕ) (hp : 1 < p) (size : p < 2^42)
    (hm : m = p-1) (test : valPow p a 42 (p-1) = 1)
    (data : Good p a m) : Nat.Prime p := by
  apply lucas_primality p (a : ZMod p)
  · rw [← value _ _ 42 _ (by omega),test,Nat.cast_one]
  · rw [hm] at data
    exact data

lemma p2 : Nat.Prime 2 := by norm_num
lemma p5 : Nat.Prime 5 := by norm_num
lemma p23 : Nat.Prime 23 := by norm_num
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p4600000001 : Nat.Prime 4600000001 := 
  check 4600000001 3 (2*(2*(2*(2*(2*(2*(2*(2*(2*(5*(5*(5*(5*(5*(5*(5*(5*(23*1)))))))))))))))))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p5 rfl (step (by decide) (by decide) p5 rfl (step (by decide) (by decide) p5 rfl (step (by decide) (by decide) p5 rfl (step (by decide) (by decide) p5 rfl (step (by decide) (by decide) p5 rfl (step (by decide) (by decide) p5 rfl (step (by decide) (by decide) p5 rfl (step (by decide) (by decide) p23 rfl (nil)))))))))))))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p230000000051 : Nat.Prime 230000000051 := 
  check 230000000051 2 (2*(5*(5*(4600000001*1)))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p5 rfl (step (by decide) (by decide) p5 rfl (step (by decide) (by decide) p4600000001 rfl (nil)))))
lemma p37 : Nat.Prime 37 := by norm_num
lemma p3 : Nat.Prime 3 := by norm_num
lemma p499 : Nat.Prime 499 := by norm_num
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p8263441 : Nat.Prime 8263441 := 
  check 8263441 11 (2*(2*(2*(2*(3*(3*(5*(23*(499*1))))))))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p3 rfl (step (by decide) (by decide) p3 rfl (step (by decide) (by decide) p5 rfl (step (by decide) (by decide) p23 rfl (step (by decide) (by decide) p499 rfl (nil))))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p1222989269 : Nat.Prime 1222989269 := 
  check 1222989269 2 (2*(2*(37*(8263441*1)))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p37 rfl (step (by decide) (by decide) p8263441 rfl (nil)))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p61149463451 : Nat.Prime 61149463451 := 
  check 61149463451 2 (2*(5*(5*(1222989269*1)))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p5 rfl (step (by decide) (by decide) p5 rfl (step (by decide) (by decide) p1222989269 rfl (nil)))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p122298926903 : Nat.Prime 122298926903 := 
  check 122298926903 5 (2*(61149463451*1)) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p61149463451 rfl (nil)))
lemma p41539 : Nat.Prime 41539 := by norm_num
lemma p17497 : Nat.Prime 17497 := by norm_num
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p1889677 : Nat.Prime 1889677 := 
  check 1889677 2 (2*(2*(3*(3*(3*(17497*1)))))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p3 rfl (step (by decide) (by decide) p3 rfl (step (by decide) (by decide) p3 rfl (step (by decide) (by decide) p17497 rfl (nil)))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p7558709 : Nat.Prime 7558709 := 
  check 7558709 2 (2*(2*(1889677*1))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p1889677 rfl (nil))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p627962426303 : Nat.Prime 627962426303 := 
  check 627962426303 5 (2*(41539*(7558709*1))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p41539 rfl (step (by decide) (by decide) p7558709 rfl (nil))))
lemma p29 : Nat.Prime 29 := by norm_num
lemma p11 : Nat.Prime 11 := by norm_num
lemma p33521 : Nat.Prime 33521 := by norm_num
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p6637159 : Nat.Prime 6637159 := 
  check 6637159 3 (2*(3*(3*(11*(33521*1))))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p3 rfl (step (by decide) (by decide) p3 rfl (step (by decide) (by decide) p11 rfl (step (by decide) (by decide) p33521 rfl (nil))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p1539820889 : Nat.Prime 1539820889 := 
  check 1539820889 3 (2*(2*(2*(29*(6637159*1))))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p29 rfl (step (by decide) (by decide) p6637159 rfl (nil))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p36955701337 : Nat.Prime 36955701337 := 
  check 36955701337 5 (2*(2*(2*(3*(1539820889*1))))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p3 rfl (step (by decide) (by decide) p1539820889 rfl (nil))))))
lemma p17 : Nat.Prime 17 := by norm_num
lemma p173 : Nat.Prime 173 := by norm_num
lemma p449 : Nat.Prime 449 := by norm_num
lemma p547 : Nat.Prime 547 := by norm_num
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p1048806350197 : Nat.Prime 1048806350197 := 
  check 1048806350197 2 (2*(2*(3*(11*(11*(17*(173*(449*(547*1))))))))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p3 rfl (step (by decide) (by decide) p11 rfl (step (by decide) (by decide) p11 rfl (step (by decide) (by decide) p17 rfl (step (by decide) (by decide) p173 rfl (step (by decide) (by decide) p449 rfl (step (by decide) (by decide) p547 rfl (nil))))))))))
lemma p2399 : Nat.Prime 2399 := by norm_num
lemma p315937 : Nat.Prime 315937 := by norm_num
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p3159371 : Nat.Prime 3159371 := 
  check 3159371 2 (2*(5*(315937*1))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p5 rfl (step (by decide) (by decide) p315937 rfl (nil))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p6318743 : Nat.Prime 6318743 := 
  check 6318743 5 (2*(3159371*1)) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p3159371 rfl (nil)))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p90951986743 : Nat.Prime 90951986743 := 
  check 90951986743 5 (2*(3*(2399*(6318743*1)))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p3 rfl (step (by decide) (by decide) p2399 rfl (step (by decide) (by decide) p6318743 rfl (nil)))))
lemma p7 : Nat.Prime 7 := by norm_num
lemma p677 : Nat.Prime 677 := by norm_num
lemma p5717 : Nat.Prime 5717 := by norm_num
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p9753430681 : Nat.Prime 9753430681 := 
  check 9753430681 13 (2*(2*(2*(3*(3*(5*(7*(677*(5717*1))))))))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p3 rfl (step (by decide) (by decide) p3 rfl (step (by decide) (by decide) p5 rfl (step (by decide) (by decide) p7 rfl (step (by decide) (by decide) p677 rfl (step (by decide) (by decide) p5717 rfl (nil))))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p156054890897 : Nat.Prime 156054890897 := 
  check 156054890897 3 (2*(2*(2*(2*(9753430681*1))))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p9753430681 rfl (nil))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p936329345383 : Nat.Prime 936329345383 := 
  check 936329345383 5 (2*(3*(156054890897*1))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p3 rfl (step (by decide) (by decide) p156054890897 rfl (nil))))
lemma p107 : Nat.Prime 107 := by norm_num
lemma p207287 : Nat.Prime 207287 := by norm_num
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p15836312227 : Nat.Prime 15836312227 := 
  check 15836312227 2 (2*(3*(7*(17*(107*(207287*1)))))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p3 rfl (step (by decide) (by decide) p7 rfl (step (by decide) (by decide) p17 rfl (step (by decide) (by decide) p107 rfl (step (by decide) (by decide) p207287 rfl (nil)))))))
lemma p71 : Nat.Prime 71 := by norm_num
lemma p709 : Nat.Prime 709 := by norm_num
lemma p769 : Nat.Prime 769 := by norm_num
lemma p4517 : Nat.Prime 4517 := by norm_num
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p699424764989 : Nat.Prime 699424764989 := 
  check 699424764989 2 (2*(2*(71*(709*(769*(4517*1)))))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p71 rfl (step (by decide) (by decide) p709 rfl (step (by decide) (by decide) p769 rfl (step (by decide) (by decide) p4517 rfl (nil)))))))
lemma p41 : Nat.Prime 41 := by norm_num
lemma p223 : Nat.Prime 223 := by norm_num
lemma p2819 : Nat.Prime 2819 := by norm_num
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p257741171 : Nat.Prime 257741171 := 
  check 257741171 6 (2*(5*(41*(223*(2819*1))))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p5 rfl (step (by decide) (by decide) p41 rfl (step (by decide) (by decide) p223 rfl (step (by decide) (by decide) p2819 rfl (nil))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p1546447027 : Nat.Prime 1546447027 := 
  check 1546447027 3 (2*(3*(257741171*1))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p3 rfl (step (by decide) (by decide) p257741171 rfl (nil))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p139180232431 : Nat.Prime 139180232431 := 
  check 139180232431 3 (2*(3*(3*(5*(1546447027*1))))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p3 rfl (step (by decide) (by decide) p3 rfl (step (by decide) (by decide) p5 rfl (step (by decide) (by decide) p1546447027 rfl (nil))))))
lemma p28433 : Nat.Prime 28433 := by norm_num
lemma p47 : Nat.Prime 47 := by norm_num
lemma p131 : Nat.Prime 131 := by norm_num
lemma p179 : Nat.Prime 179 := by norm_num
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p2204207 : Nat.Prime 2204207 := 
  check 2204207 5 (2*(47*(131*(179*1)))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p47 rfl (step (by decide) (by decide) p131 rfl (step (by decide) (by decide) p179 rfl (nil)))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p376033305787 : Nat.Prime 376033305787 := 
  check 376033305787 5 (2*(3*(28433*(2204207*1)))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p3 rfl (step (by decide) (by decide) p28433 rfl (step (by decide) (by decide) p2204207 rfl (nil)))))
lemma p383 : Nat.Prime 383 := by norm_num
lemma p191 : Nat.Prime 191 := by norm_num
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p702881 : Nat.Prime 702881 := 
  check 702881 3 (2*(2*(2*(2*(2*(5*(23*(191*1)))))))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p5 rfl (step (by decide) (by decide) p23 rfl (step (by decide) (by decide) p191 rfl (nil)))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p4217287 : Nat.Prime 4217287 := 
  check 4217287 3 (2*(3*(702881*1))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p3 rfl (step (by decide) (by decide) p702881 rfl (nil))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p278340943 : Nat.Prime 278340943 := 
  check 278340943 3 (2*(3*(11*(4217287*1)))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p3 rfl (step (by decide) (by decide) p11 rfl (step (by decide) (by decide) p4217287 rfl (nil)))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p213209162339 : Nat.Prime 213209162339 := 
  check 213209162339 2 (2*(383*(278340943*1))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p383 rfl (step (by decide) (by decide) p278340943 rfl (nil))))
lemma p61 : Nat.Prime 61 := by norm_num
lemma p103 : Nat.Prime 103 := by norm_num
lemma p70687 : Nat.Prime 70687 := by norm_num
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p2562827873 : Nat.Prime 2562827873 := 
  check 2562827873 3 (2*(2*(2*(2*(2*(11*(103*(70687*1)))))))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p11 rfl (step (by decide) (by decide) p103 rfl (step (by decide) (by decide) p70687 rfl (nil)))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p312665000507 : Nat.Prime 312665000507 := 
  check 312665000507 2 (2*(61*(2562827873*1))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p61 rfl (step (by decide) (by decide) p2562827873 rfl (nil))))
lemma p32257 : Nat.Prime 32257 := by norm_num
lemma p140897 : Nat.Prime 140897 := by norm_num
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p109077948697 : Nat.Prime 109077948697 := 
  check 109077948697 5 (2*(2*(2*(3*(32257*(140897*1)))))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p3 rfl (step (by decide) (by decide) p32257 rfl (step (by decide) (by decide) p140897 rfl (nil)))))))
lemma p43 : Nat.Prime 43 := by norm_num
lemma p3467 : Nat.Prime 3467 := by norm_num
lemma p235889 : Nat.Prime 235889 := by norm_num
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p140666272037 : Nat.Prime 140666272037 := 
  check 140666272037 2 (2*(2*(43*(3467*(235889*1))))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p43 rfl (step (by decide) (by decide) p3467 rfl (step (by decide) (by decide) p235889 rfl (nil))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p1969327808519 : Nat.Prime 1969327808519 := 
  check 1969327808519 7 (2*(7*(140666272037*1))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p7 rfl (step (by decide) (by decide) p140666272037 rfl (nil))))
lemma p313 : Nat.Prime 313 := by norm_num
lemma p2543 : Nat.Prime 2543 := by norm_num
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p1281673 : Nat.Prime 1281673 := 
  check 1281673 5 (2*(2*(2*(3*(3*(7*(2543*1))))))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p3 rfl (step (by decide) (by decide) p3 rfl (step (by decide) (by decide) p7 rfl (step (by decide) (by decide) p2543 rfl (nil))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p60174547351 : Nat.Prime 60174547351 := 
  check 60174547351 6 (2*(3*(5*(5*(313*(1281673*1)))))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p3 rfl (step (by decide) (by decide) p5 rfl (step (by decide) (by decide) p5 rfl (step (by decide) (by decide) p313 rfl (step (by decide) (by decide) p1281673 rfl (nil)))))))
lemma p1523 : Nat.Prime 1523 := by norm_num
lemma p19717 : Nat.Prime 19717 := by norm_num
end Cert
end Twelve

namespace Twelve.Cert
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p233505434017 : Nat.Prime 233505434017 := 
  check 233505434017 13 (2*(2*(2*(2*(2*(3*(3*(3*(3*(3*(1523*(19717*1)))))))))))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p3 rfl (step (by decide) (by decide) p3 rfl (step (by decide) (by decide) p3 rfl (step (by decide) (by decide) p3 rfl (step (by decide) (by decide) p3 rfl (step (by decide) (by decide) p1523 rfl (step (by decide) (by decide) p19717 rfl (nil)))))))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p934021736069 : Nat.Prime 934021736069 := 
  check 934021736069 2 (2*(2*(233505434017*1))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p233505434017 rfl (nil))))
lemma p1013 : Nat.Prime 1013 := by norm_num
lemma p229589 : Nat.Prime 229589 := by norm_num
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p11479451 : Nat.Prime 11479451 := 
  check 11479451 2 (2*(5*(5*(229589*1)))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p5 rfl (step (by decide) (by decide) p5 rfl (step (by decide) (by decide) p229589 rfl (nil)))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p69772103179 : Nat.Prime 69772103179 := 
  check 69772103179 2 (2*(3*(1013*(11479451*1)))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p3 rfl (step (by decide) (by decide) p1013 rfl (step (by decide) (by decide) p11479451 rfl (nil)))))
lemma p19 : Nat.Prime 19 := by norm_num
lemma p89 : Nat.Prime 89 := by norm_num
lemma p99131 : Nat.Prime 99131 := by norm_num
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p393261202267 : Nat.Prime 393261202267 := 
  check 393261202267 2 (2*(3*(17*(19*(23*(89*(99131*1))))))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p3 rfl (step (by decide) (by decide) p17 rfl (step (by decide) (by decide) p19 rfl (step (by decide) (by decide) p23 rfl (step (by decide) (by decide) p89 rfl (step (by decide) (by decide) p99131 rfl (nil))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p2359567213603 : Nat.Prime 2359567213603 := 
  check 2359567213603 2 (2*(3*(393261202267*1))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p3 rfl (step (by decide) (by decide) p393261202267 rfl (nil))))
lemma p31 : Nat.Prime 31 := by norm_num
lemma p797 : Nat.Prime 797 := by norm_num
lemma p53401 : Nat.Prime 53401 := by norm_num
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p50136383267 : Nat.Prime 50136383267 := 
  check 50136383267 2 (2*(19*(31*(797*(53401*1))))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p19 rfl (step (by decide) (by decide) p31 rfl (step (by decide) (by decide) p797 rfl (step (by decide) (by decide) p53401 rfl (nil))))))
lemma p29077 : Nat.Prime 29077 := by norm_num
lemma p150131 : Nat.Prime 150131 := by norm_num
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p1519144962277 : Nat.Prime 1519144962277 := 
  check 1519144962277 2 (2*(2*(3*(29*(29077*(150131*1)))))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p3 rfl (step (by decide) (by decide) p29 rfl (step (by decide) (by decide) p29077 rfl (step (by decide) (by decide) p150131 rfl (nil)))))))
lemma p619 : Nat.Prime 619 := by norm_num
lemma p28001 : Nat.Prime 28001 := by norm_num
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p1400051 : Nat.Prime 1400051 := 
  check 1400051 10 (2*(5*(5*(28001*1)))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p5 rfl (step (by decide) (by decide) p5 rfl (step (by decide) (by decide) p28001 rfl (nil)))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p72797051797 : Nat.Prime 72797051797 := 
  check 72797051797 2 (2*(2*(3*(7*(619*(1400051*1)))))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p3 rfl (step (by decide) (by decide) p7 rfl (step (by decide) (by decide) p619 rfl (step (by decide) (by decide) p1400051 rfl (nil)))))))
lemma p2741 : Nat.Prime 2741 := by norm_num
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p316640321 : Nat.Prime 316640321 := 
  check 316640321 3 (2*(2*(2*(2*(2*(2*(5*(19*(19*(2741*1)))))))))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p5 rfl (step (by decide) (by decide) p19 rfl (step (by decide) (by decide) p19 rfl (step (by decide) (by decide) p2741 rfl (nil)))))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p36730277237 : Nat.Prime 36730277237 := 
  check 36730277237 2 (2*(2*(29*(316640321*1)))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p29 rfl (step (by decide) (by decide) p316640321 rfl (nil)))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p1322289980533 : Nat.Prime 1322289980533 := 
  check 1322289980533 2 (2*(2*(3*(3*(36730277237*1))))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p3 rfl (step (by decide) (by decide) p3 rfl (step (by decide) (by decide) p36730277237 rfl (nil))))))
lemma p2861 : Nat.Prime 2861 := by norm_num
lemma p26489 : Nat.Prime 26489 := by norm_num
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p400144953121 : Nat.Prime 400144953121 := 
  check 400144953121 46 (2*(2*(2*(2*(2*(3*(5*(11*(2861*(26489*1)))))))))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p3 rfl (step (by decide) (by decide) p5 rfl (step (by decide) (by decide) p11 rfl (step (by decide) (by decide) p2861 rfl (step (by decide) (by decide) p26489 rfl (nil)))))))))))
lemma p253819 : Nat.Prime 253819 := by norm_num
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p1180258351 : Nat.Prime 1180258351 := 
  check 1180258351 12 (2*(3*(5*(5*(31*(253819*1)))))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p3 rfl (step (by decide) (by decide) p5 rfl (step (by decide) (by decide) p5 rfl (step (by decide) (by decide) p31 rfl (step (by decide) (by decide) p253819 rfl (nil)))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p1324249869823 : Nat.Prime 1324249869823 := 
  check 1324249869823 3 (2*(3*(11*(17*(1180258351*1))))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p3 rfl (step (by decide) (by decide) p11 rfl (step (by decide) (by decide) p17 rfl (step (by decide) (by decide) p1180258351 rfl (nil))))))
lemma p73 : Nat.Prime 73 := by norm_num
lemma p137 : Nat.Prime 137 := by norm_num
lemma p1889 : Nat.Prime 1889 := by norm_num
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p8798963 : Nat.Prime 8798963 := 
  check 8798963 2 (2*(17*(137*(1889*1)))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p17 rfl (step (by decide) (by decide) p137 rfl (step (by decide) (by decide) p1889 rfl (nil)))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p89925401861 : Nat.Prime 89925401861 := 
  check 89925401861 2 (2*(2*(5*(7*(73*(8798963*1)))))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p5 rfl (step (by decide) (by decide) p7 rfl (step (by decide) (by decide) p73 rfl (step (by decide) (by decide) p8798963 rfl (nil)))))))
lemma p509 : Nat.Prime 509 := by norm_num
lemma p1049 : Nat.Prime 1049 := by norm_num
lemma p54877 : Nat.Prime 54877 := by norm_num
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p548771 : Nat.Prime 548771 := 
  check 548771 2 (2*(5*(54877*1))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p5 rfl (step (by decide) (by decide) p54877 rfl (nil))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p1097543 : Nat.Prime 1097543 := 
  check 1097543 5 (2*(548771*1)) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p548771 rfl (nil)))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p1172046413927 : Nat.Prime 1172046413927 := 
  check 1172046413927 5 (2*(509*(1049*(1097543*1)))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p509 rfl (step (by decide) (by decide) p1049 rfl (step (by decide) (by decide) p1097543 rfl (nil)))))
lemma p13 : Nat.Prime 13 := by norm_num
lemma p149 : Nat.Prime 149 := by norm_num
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p898769 : Nat.Prime 898769 := 
  check 898769 3 (2*(2*(2*(2*(13*(29*(149*1))))))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p13 rfl (step (by decide) (by decide) p29 rfl (step (by decide) (by decide) p149 rfl (nil))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p206716871 : Nat.Prime 206716871 := 
  check 206716871 11 (2*(5*(23*(898769*1)))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p5 rfl (step (by decide) (by decide) p23 rfl (step (by decide) (by decide) p898769 rfl (nil)))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p4134337421 : Nat.Prime 4134337421 := 
  check 4134337421 3 (2*(2*(5*(206716871*1)))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p5 rfl (step (by decide) (by decide) p206716871 rfl (nil)))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p124030122631 : Nat.Prime 124030122631 := 
  check 124030122631 3 (2*(3*(5*(4134337421*1)))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p3 rfl (step (by decide) (by decide) p5 rfl (step (by decide) (by decide) p4134337421 rfl (nil)))))
lemma p2767 : Nat.Prime 2767 := by norm_num
lemma p18397 : Nat.Prime 18397 := by norm_num
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p3054269941 : Nat.Prime 3054269941 := 
  check 3054269941 14 (2*(2*(3*(5*(2767*(18397*1)))))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p3 rfl (step (by decide) (by decide) p5 rfl (step (by decide) (by decide) p2767 rfl (step (by decide) (by decide) p18397 rfl (nil)))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p934606601947 : Nat.Prime 934606601947 := 
  check 934606601947 2 (2*(3*(3*(17*(3054269941*1))))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p3 rfl (step (by decide) (by decide) p3 rfl (step (by decide) (by decide) p17 rfl (step (by decide) (by decide) p3054269941 rfl (nil))))))
lemma p7487 : Nat.Prime 7487 := by norm_num
lemma p180181 : Nat.Prime 180181 := by norm_num
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p67450757351 : Nat.Prime 67450757351 := 
  check 67450757351 19 (2*(5*(5*(7487*(180181*1))))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p5 rfl (step (by decide) (by decide) p5 rfl (step (by decide) (by decide) p7487 rfl (step (by decide) (by decide) p180181 rfl (nil))))))
lemma p67 : Nat.Prime 67 := by norm_num
lemma p13127 : Nat.Prime 13127 := by norm_num
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p550022061367 : Nat.Prime 550022061367 := 
  check 550022061367 3 (2*(3*(3*(3*(37*(67*(313*(13127*1)))))))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p3 rfl (step (by decide) (by decide) p3 rfl (step (by decide) (by decide) p3 rfl (step (by decide) (by decide) p37 rfl (step (by decide) (by decide) p67 rfl (step (by decide) (by decide) p313 rfl (step (by decide) (by decide) p13127 rfl (nil)))))))))
lemma p266261 : Nat.Prime 266261 := by norm_num
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p86850610547 : Nat.Prime 86850610547 := 
  check 86850610547 2 (2*(7*(23*(1013*(266261*1))))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p7 rfl (step (by decide) (by decide) p23 rfl (step (by decide) (by decide) p1013 rfl (step (by decide) (by decide) p266261 rfl (nil))))))
lemma p263 : Nat.Prime 263 := by norm_num
lemma p2957 : Nat.Prime 2957 := by norm_num
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p615931273 : Nat.Prime 615931273 := 
  check 615931273 5 (2*(2*(2*(3*(3*(11*(263*(2957*1)))))))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p3 rfl (step (by decide) (by decide) p3 rfl (step (by decide) (by decide) p11 rfl (step (by decide) (by decide) p263 rfl (step (by decide) (by decide) p2957 rfl (nil)))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p745276840331 : Nat.Prime 745276840331 := 
  check 745276840331 2 (2*(5*(11*(11*(615931273*1))))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p5 rfl (step (by decide) (by decide) p11 rfl (step (by decide) (by decide) p11 rfl (step (by decide) (by decide) p615931273 rfl (nil))))))
lemma p977 : Nat.Prime 977 := by norm_num
lemma p84481 : Nat.Prime 84481 := by norm_num
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p46551396469 : Nat.Prime 46551396469 := 
  check 46551396469 6 (2*(2*(3*(47*(977*(84481*1)))))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p3 rfl (step (by decide) (by decide) p47 rfl (step (by decide) (by decide) p977 rfl (step (by decide) (by decide) p84481 rfl (nil)))))))
lemma p9533 : Nat.Prime 9533 := by norm_num
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p3113573131 : Nat.Prime 3113573131 := 
  check 3113573131 10 (2*(3*(3*(5*(19*(191*(9533*1))))))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p3 rfl (step (by decide) (by decide) p3 rfl (step (by decide) (by decide) p5 rfl (step (by decide) (by decide) p19 rfl (step (by decide) (by decide) p191 rfl (step (by decide) (by decide) p9533 rfl (nil))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p31135731311 : Nat.Prime 31135731311 := 
  check 31135731311 11 (2*(5*(3113573131*1))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p5 rfl (step (by decide) (by decide) p3113573131 rfl (nil))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p1183157789819 : Nat.Prime 1183157789819 := 
  check 1183157789819 2 (2*(19*(31135731311*1))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p19 rfl (step (by decide) (by decide) p31135731311 rfl (nil))))
lemma p3121 : Nat.Prime 3121 := by norm_num
lemma p27259 : Nat.Prime 27259 := by norm_num
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1300000 in
lemma p46791436451 : Nat.Prime 46791436451 := 
  check 46791436451 6 (2*(5*(5*(11*(3121*(27259*1)))))) (by decide) (by decide) rfl rfl
    (step (by decide) (by decide) p2 rfl (step (by decide) (by decide) p5 rfl (step (by decide) (by decide) p5 rfl (step (by decide) (by decide) p11 rfl (step (by decide) (by decide) p3121 rfl (step (by decide) (by decide) p27259 rfl (nil)))))))
end Twelve.Cert

namespace Twelve
noncomputable section
open Finset
def F : Fin 39 → E := ![
  ((50055,314699),(230000000051,122298926903)),
  ((27451,267883),(627962426303,122298926903)),
  ((63493,274079),(627962426303,36955701337)),
  ((38675,255371),(1048806350197,36955701337)),
  ((20335,315249),(1048806350197,90951986743)),
  ((21643,326931),(936329345383,90951986743)),
  ((47381,355877),(936329345383,15836312227)),
  ((63789,340003),(699424764989,15836312227)),
  ((35013,183295),(699424764989,139180232431)),
  ((35951,262115),(376033305787,139180232431)),
  ((34697,173317),(376033305787,213209162339)),
  ((27345,205013),(230000000051,213209162339)),
  ((37961,349575),(312665000507,109077948697)),
  ((19493,106455),(1969327808519,109077948697)),
  ((18727,218039),(1969327808519,60174547351)),
  ((40075,208877),(934021736069,60174547351)),
  ((34055,260733),(934021736069,69772103179)),
  ((15073,206877),(2359567213603,69772103179)),
  ((18671,118567),(2359567213603,50136383267)),
  ((24189,264347),(1519144962277,50136383267)),
  ((24321,179305),(1519144962277,72797051797)),
  ((17579,367535),(1322289980533,72797051797)),
  ((15377,74141),(1322289980533,400144953121)),
  ((19327,109853),(312665000507,400144953121)),
  ((22539,224105),(1324249869823,89925401861)),
  ((21121,280735),(1172046413927,89925401861)),
  ((29749,122009),(1172046413927,124030122631)),
  ((19943,252851),(934606601947,124030122631)),
  ((34111,268635),(934606601947,67450757351)),
  ((59761,253965),(550022061367,67450757351)),
  ((42257,308089),(550022061367,86850610547)),
  ((33693,286577),(745276840331,86850610547)),
  ((44517,361375),(745276840331,46551396469)),
  ((32203,255605),(1183157789819,46551396469)),
  ((30421,299353),(1183157789819,46791436451)),
  ((28941,249509),(1324249869823,46791436451)),
  ((40231,199439),(627962426303,124030122631)),
  ((22609,148163),(1969327808519,36955701337)),
  ((24757,348713),(1172046413927,60174547351))]
def sx (i : Fin 39) := decide (i.val < 36 ∧ (Nat.mod i.val 4 = 0 ∨ Nat.mod i.val 4 = 3))
def sy (i : Fin 39) := decide (i.val < 36 ∧ Nat.mod i.val 4 < 2)
def label (u : ℕ) (s : Bool) := if s then pos u else neg u
def facts (e : E) (l h : Bool) : Prop := ok e ∧ label e.1.1 l ∧ label e.1.2 h

lemma edgeOK (a b p q : ℕ) (l h : Bool) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (he : a*p + b*q = N ∧ p ≠ q ∧ N < p^2 ∧ N < q^2 ∧ N < a^4 ∧ b^3 ≤ N ∧
      4*a < b ∧ 1 ≤ a ∧ a ≤ N ∧ 1 ≤ b ∧ b ≤ N ∧ 1 ≤ p ∧ p ≤ N ∧ 1 ≤ q ∧ q ≤ N ∧
      Nat.mod a 2 = 1 ∧ Nat.mod b 2 = 1) (ha : label a l) (hb : label b h) :
    facts ((a,b),(p,q)) l h := by
  obtain ⟨e,ne,p2,q2,a4,b3,gr,a1,an,b1,bn,p1,pn,q1,qn,oa,ob⟩ := he
  unfold facts ok
  rw [pool,mem_filter]
  refine ⟨⟨⟨?_,e,ne,hp,hq,p2,q2,?_,?_,a4,b3,?_⟩,
    Nat.odd_iff.mpr oa,Nat.odd_iff.mpr ob,?_,?_⟩,ha,hb⟩
  · simp only [J,mem_product,mem_Icc]
    exact ⟨⟨⟨a1,an⟩,⟨b1,bn⟩⟩,⟨⟨p1,pn⟩,⟨q1,qn⟩⟩⟩
  · rw [growth.1]; exact Nat.mul_pos a1 p1
  · change a*p+margin < N
    rw [growth.1,Nat.add_zero,← e]
    exact Nat.lt_add_of_pos_right (Nat.mul_pos b1 q1)
  · change (a:ℝ) * Real.exp (L^(3/50:ℝ)) < b
    have gg : 4*(a:ℝ) < b := by exact_mod_cast gr
    rw [mul_comm]
    exact lt_trans (mul_lt_mul_of_pos_right growth.2 (by positivity)) gg
  · cases l
    · exact .inr ha
    · exact .inl ha
  · cases h
    · exact .inr hb
    · exact .inl hb

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 6000 in
lemma tab (i : Fin 39) : facts (F i) (sx i) (sy i) := by
  fin_cases i
  · exact edgeOK 50055 314699 230000000051 122298926903 true true Cert.p230000000051 Cert.p122298926903 (by decide)
      (certpos 50055 3 5 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by decide))
      (certpos 314699 7 11 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by decide))
  · exact edgeOK 27451 267883 627962426303 122298926903 false true Cert.p627962426303 Cert.p122298926903 (by decide)
      (certneg 27451 (by decide) (by decide) (by decide))
      (certpos 267883 7 11 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by decide))
  · exact edgeOK 63493 274079 627962426303 36955701337 false false Cert.p627962426303 Cert.p36955701337 (by decide)
      (certneg 63493 (by decide) (by decide) (by decide))
      (certneg 274079 (by decide) (by decide) (by decide))
  · exact edgeOK 38675 255371 1048806350197 36955701337 true false Cert.p1048806350197 Cert.p36955701337 (by decide)
      (certpos 38675 5 7 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by decide))
      (certneg 255371 (by decide) (by decide) (by decide))
  · exact edgeOK 20335 315249 1048806350197 90951986743 true true Cert.p1048806350197 Cert.p90951986743 (by decide)
      (certpos 20335 5 7 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by decide))
      (certpos 315249 3 11 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by decide))
  · exact edgeOK 21643 326931 936329345383 90951986743 false true Cert.p936329345383 Cert.p90951986743 (by decide)
      (certneg 21643 (by decide) (by decide) (by decide))
      (certpos 326931 3 11 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by decide))
  · exact edgeOK 47381 355877 936329345383 15836312227 false false Cert.p936329345383 Cert.p15836312227 (by decide)
      (certneg 47381 (by decide) (by decide) (by decide))
      (certneg 355877 (by decide) (by decide) (by decide))
  · exact edgeOK 63789 340003 699424764989 15836312227 true false Cert.p699424764989 Cert.p15836312227 (by decide)
      (certpos 63789 3 11 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by decide))
      (certneg 340003 (by decide) (by decide) (by decide))
  · exact edgeOK 35013 183295 699424764989 139180232431 true true Cert.p699424764989 Cert.p139180232431 (by decide)
      (certpos 35013 3 11 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by decide))
      (certpos 183295 5 7 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by decide))
  · exact edgeOK 35951 262115 376033305787 139180232431 false true Cert.p376033305787 Cert.p139180232431 (by decide)
      (certneg 35951 (by decide) (by decide) (by decide))
      (certpos 262115 5 7 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by decide))
  · exact edgeOK 34697 173317 376033305787 213209162339 false false Cert.p376033305787 Cert.p213209162339 (by decide)
      (certneg 34697 (by decide) (by decide) (by decide))
      (certneg 173317 (by decide) (by decide) (by decide))
  · exact edgeOK 27345 205013 230000000051 213209162339 true false Cert.p230000000051 Cert.p213209162339 (by decide)
      (certpos 27345 3 5 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by decide))
      (certneg 205013 (by decide) (by decide) (by decide))
  · exact edgeOK 37961 349575 312665000507 109077948697 true true Cert.p312665000507 Cert.p109077948697 (by decide)
      (certpos 37961 7 11 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by decide))
      (certpos 349575 3 5 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by decide))
  · exact edgeOK 19493 106455 1969327808519 109077948697 false true Cert.p1969327808519 Cert.p109077948697 (by decide)
      (certneg 19493 (by decide) (by decide) (by decide))
      (certpos 106455 3 5 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by decide))
  · exact edgeOK 18727 218039 1969327808519 60174547351 false false Cert.p1969327808519 Cert.p60174547351 (by decide)
      (certneg 18727 (by decide) (by decide) (by decide))
      (certneg 218039 (by decide) (by decide) (by decide))
  · exact edgeOK 40075 208877 934021736069 60174547351 true false Cert.p934021736069 Cert.p60174547351 (by decide)
      (certpos 40075 5 7 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by decide))
      (certneg 208877 (by decide) (by decide) (by decide))
  · exact edgeOK 34055 260733 934021736069 69772103179 true true Cert.p934021736069 Cert.p69772103179 (by decide)
      (certpos 34055 5 7 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by decide))
      (certpos 260733 3 11 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by decide))
  · exact edgeOK 15073 206877 2359567213603 69772103179 false true Cert.p2359567213603 Cert.p69772103179 (by decide)
      (certneg 15073 (by decide) (by decide) (by decide))
      (certpos 206877 3 11 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by decide))
  · exact edgeOK 18671 118567 2359567213603 50136383267 false false Cert.p2359567213603 Cert.p50136383267 (by decide)
      (certneg 18671 (by decide) (by decide) (by decide))
      (certneg 118567 (by decide) (by decide) (by decide))
  · exact edgeOK 24189 264347 1519144962277 50136383267 true false Cert.p1519144962277 Cert.p50136383267 (by decide)
      (certpos 24189 3 11 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by decide))
      (certneg 264347 (by decide) (by decide) (by decide))
  · exact edgeOK 24321 179305 1519144962277 72797051797 true true Cert.p1519144962277 Cert.p72797051797 (by decide)
      (certpos 24321 3 11 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by decide))
      (certpos 179305 5 7 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by decide))
  · exact edgeOK 17579 367535 1322289980533 72797051797 false true Cert.p1322289980533 Cert.p72797051797 (by decide)
      (certneg 17579 (by decide) (by decide) (by decide))
      (certpos 367535 5 7 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by decide))
  · exact edgeOK 15377 74141 1322289980533 400144953121 false false Cert.p1322289980533 Cert.p400144953121 (by decide)
      (certneg 15377 (by decide) (by decide) (by decide))
      (certneg 74141 (by decide) (by decide) (by decide))
  · exact edgeOK 19327 109853 312665000507 400144953121 true false Cert.p312665000507 Cert.p400144953121 (by decide)
      (certpos 19327 7 11 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by decide))
      (certneg 109853 (by decide) (by decide) (by decide))
  · exact edgeOK 22539 224105 1324249869823 89925401861 true true Cert.p1324249869823 Cert.p89925401861 (by decide)
      (certpos 22539 3 11 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by decide))
      (certpos 224105 5 7 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by decide))
  · exact edgeOK 21121 280735 1172046413927 89925401861 false true Cert.p1172046413927 Cert.p89925401861 (by decide)
      (certneg 21121 (by decide) (by decide) (by decide))
      (certpos 280735 5 7 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by decide))
  · exact edgeOK 29749 122009 1172046413927 124030122631 false false Cert.p1172046413927 Cert.p124030122631 (by decide)
      (certneg 29749 (by decide) (by decide) (by decide))
      (certneg 122009 (by decide) (by decide) (by decide))
  · exact edgeOK 19943 252851 934606601947 124030122631 true false Cert.p934606601947 Cert.p124030122631 (by decide)
      (certpos 19943 7 11 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by decide))
      (certneg 252851 (by decide) (by decide) (by decide))
  · exact edgeOK 34111 268635 934606601947 67450757351 true true Cert.p934606601947 Cert.p67450757351 (by decide)
      (certpos 34111 7 11 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by decide))
      (certpos 268635 3 5 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by decide))
  · exact edgeOK 59761 253965 550022061367 67450757351 false true Cert.p550022061367 Cert.p67450757351 (by decide)
      (certneg 59761 (by decide) (by decide) (by decide))
      (certpos 253965 3 5 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by decide))
  · exact edgeOK 42257 308089 550022061367 86850610547 false false Cert.p550022061367 Cert.p86850610547 (by decide)
      (certneg 42257 (by decide) (by decide) (by decide))
      (certneg 308089 (by decide) (by decide) (by decide))
  · exact edgeOK 33693 286577 745276840331 86850610547 true false Cert.p745276840331 Cert.p86850610547 (by decide)
      (certpos 33693 3 11 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by decide))
      (certneg 286577 (by decide) (by decide) (by decide))
  · exact edgeOK 44517 361375 745276840331 46551396469 true true Cert.p745276840331 Cert.p46551396469 (by decide)
      (certpos 44517 3 11 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by decide))
      (certpos 361375 5 7 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by decide))
  · exact edgeOK 32203 255605 1183157789819 46551396469 false true Cert.p1183157789819 Cert.p46551396469 (by decide)
      (certneg 32203 (by decide) (by decide) (by decide))
      (certpos 255605 5 7 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by decide))
  · exact edgeOK 30421 299353 1183157789819 46791436451 false false Cert.p1183157789819 Cert.p46791436451 (by decide)
      (certneg 30421 (by decide) (by decide) (by decide))
      (certneg 299353 (by decide) (by decide) (by decide))
  · exact edgeOK 28941 249509 1324249869823 46791436451 true false Cert.p1324249869823 Cert.p46791436451 (by decide)
      (certpos 28941 3 11 (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by decide))
      (certneg 249509 (by decide) (by decide) (by decide))
  · exact edgeOK 40231 199439 627962426303 124030122631 false false Cert.p627962426303 Cert.p124030122631 (by decide)
      (certneg 40231 (by decide) (by decide) (by decide))
      (certneg 199439 (by decide) (by decide) (by decide))
  · exact edgeOK 22609 148163 1969327808519 36955701337 false false Cert.p1969327808519 Cert.p36955701337 (by decide)
      (certneg 22609 (by decide) (by decide) (by decide))
      (certneg 148163 (by decide) (by decide) (by decide))
  · exact edgeOK 24757 348713 1172046413927 60174547351 false false Cert.p1172046413927 Cert.p60174547351 (by decide)
      (certneg 24757 (by decide) (by decide) (by decide))
      (certneg 348713 (by decide) (by decide) (by decide))

lemma xy (i : Fin 39) : (x (F i) = if sx i then 1 else -1) ∧
    (y (F i) = if sy i then 1 else -1) := by
  obtain ⟨_,h,k⟩ := tab i
  unfold label at h k
  constructor
  · split_ifs at h ⊢ <;> exact h.1
  · split_ifs at k ⊢ <;> exact k.1

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
lemma inj : Function.Injective F := by
  have h : ∀ i j, F i = F j → i = j := by decide
  exact fun _ _ => h _ _

end
end Twelve

namespace Twelve
noncomputable section
open Finset
def rs (e : E) := (e.2.1,labs e.1.1)
def cs (e : E) := (e.2.2,labs e.1.2)
lemma rsr (e : E) : sr e = rs e := by simp [sr,rs,sig_small]
lemma csc (e : E) : sc e = cs e := by simp [sc,cs,sig_small]

def ix (j : Fin 3) (i : Fin 12) : Fin 39 := ⟨12*j.val+i.val,by omega⟩
def ring (j : Fin 3) : Cycle := fun i => F (ix j i)
def pack := univ.image ring
def allE := pack.biUnion sides
def negE (e : E) := x e = -1 ∧ y e = -1
open scoped Classical in
def links (G : Finset E) := G.filter (fun e => x e = -1 ∧ y e = -1)
def body := allE \ links allE

def walk (r : Cycle) := ∀ i : Fin 12, ok (r i) ∧
    (if Nat.mod i.val 4 = 0 ∨ Nat.mod i.val 4 = 3 then pos (r i).1.1 else neg (r i).1.1) ∧
    (if Nat.mod i.val 4 < 2 then pos (r i).1.2 else neg (r i).1.2) ∧
    (if Nat.mod i.val 2 = 0 then sc (r i) = sc (r (i+1)) else sr (r i) = sr (r (i+1)))

set_option maxHeartbeats 1800000 in
lemma cycle (j : Fin 3) : walk (ring j) := by
  intro i
  have h := tab (ix j i)
  have a : ∀ j i, sx (ix j i) = decide (Nat.mod i.val 4 = 0 ∨ Nat.mod i.val 4 = 3) ∧
                   sy (ix j i) = decide (Nat.mod i.val 4 < 2) := by decide
  refine ⟨h.1,?_,?_,?_⟩
  · simpa only [ring,label,(a j i).1,decide_eq_true_eq] using h.2.1
  · simpa only [ring,label,(a j i).2,decide_eq_true_eq] using h.2.2
  · simp only [rsr,csc]
    clear h
    revert j i
    decide

set_option maxHeartbeats 1300000 in
lemma rinj (j : Fin 3) : Function.Injective (fun i => sr (ring j (ev i))) ∧
    Function.Injective (fun i => sc (ring j (ev i))) := by
  have pr : ∀ k i l, (ring k (ev i)).2.1 = (ring k (ev l)).2.1 → i = l := by decide
  have qr : ∀ k i l, (ring k (ev i)).2.2 = (ring k (ev l)).2.2 → i = l := by decide
  exact ⟨fun _ _ h => pr j _ _ (congrArg (fun z : Side => z.1) h),
    fun _ _ h => qr j _ _ (congrArg (fun z : Side => z.1) h)⟩

lemma apart (i j : Fin 3) (ne : i ≠ j) : Disjoint (sides (ring i)) (sides (ring j)) := by
  rw [disjoint_left]
  intro e he he'
  obtain ⟨k,_,rfl⟩ := mem_image.mp he
  obtain ⟨l,_,hl⟩ := mem_image.mp he'
  have hh : ix j l = ix i k := inj hl
  have ii := congrArg Fin.val hh
  simp only [ix] at ii
  omega

lemma packcard : pack.card = 3 := by
  have pinj : Function.Injective ring := by
    intro i j e
    by_contra h
    have hd := apart i j h
    rw [e] at hd
    exact disjoint_left.mp hd (mem_image_of_mem _ (mem_univ 0)) (mem_image_of_mem _ (mem_univ 0))
  rw [pack,card_image_of_injective _ pinj,card_univ,Fintype.card_fin]

def di : Fin 9 → Fin 39 := ![2,6,10,14,18,22,26,30,34]
def bi : Fin 9 → Fin 39 := ![36,6,10,37,18,22,38,30,34]
def old (i : Fin 9) := F (di i)
def alt (i : Fin 9) := F (bi i)
def D := univ.image old
def B := univ.image alt
def both (i : Fin 39) : Prop := sx i = false ∧ sy i = false

lemma negE_iff (i : Fin 39) : negE (F i) ↔ both i := by
  rw [negE,both,(xy _).1,(xy _).2]
  cases sx i <;> cases sy i <;> norm_num

lemma all_mem (e : E) : e ∈ allE ↔ ∃ i : Fin 39, i.val < 36 ∧ F i = e := by
  constructor
  · intro h
    obtain ⟨r,hr,hh⟩ := mem_biUnion.mp h
    obtain ⟨j,_,rfl⟩ := mem_image.mp hr
    obtain ⟨i,_,rfl⟩ := mem_image.mp hh
    exact ⟨ix j i,by simp only [ix]; omega,rfl⟩
  · rintro ⟨i,h,rfl⟩
    have he : ∀ i : Fin 39, i.val < 36 → ∃ j k, ix j k = i := by decide
    obtain ⟨j,k,rfl⟩ := he i h
    exact mem_biUnion.mpr ⟨ring j,mem_image_of_mem _ (mem_univ _),
      mem_image_of_mem (ring j) (mem_univ k)⟩

lemma link_id : links allE = D := by
  ext e
  rw [links,mem_filter,all_mem,D,mem_image]
  constructor
  · rintro ⟨⟨i,hi,rfl⟩,h⟩
    have d : ∀ i : Fin 39, i.val < 36 → sx i = false ∧ sy i = false → ∃ k, di k = i := by decide
    obtain ⟨k,rfl⟩ := d i hi ((negE_iff i).mp h)
    exact ⟨k,mem_univ _,rfl⟩
  · rintro ⟨k,_,rfl⟩
    have d : ∀ k, (di k).val < 36 ∧ sx (di k) = false ∧ sy (di k) = false := by decide
    exact ⟨⟨di k,(d k).1,rfl⟩,(negE_iff _).mpr (d k).2⟩

lemma neg_alt (i : Fin 9) : ok (alt i) ∧ neg (alt i).1.1 ∧ neg (alt i).1.2 := by
  have h : ∀ i, sx (bi i) = false ∧ sy (bi i) = false := by decide
  simpa only [alt,facts,label,(h i).1,(h i).2,Bool.false_eq_true,↓reduceIte] using tab (bi i)

set_option maxHeartbeats 1800000 in
lemma changed : (D \ B).card = 3 := by decide
lemma diff : B ≠ D := by
  intro h
  have := changed
  simp [h] at this
end
end Twelve

namespace Twelve
noncomputable section
open Finset

def A0 : Fin 9 → Fin 9 → ℕ :=
  ![![63493,2400618107,204531913294,43759531210,24425008353,182787558652,40231,61870016274,19734156985],
    ![20187367495,47381,163421827960,54445248695,24552401397,36797644698,99244543226,59224769589,11978155691],
    ![2606611839,12263300930,34697,17253207740,12887202004,95752955512,50092336051,79159498830,11503505631],
    ![22609,4372609614,77185834725,18727,25681014349,44715235788,20023743494,31917176738,5407042068],
    ![15705638735,5864614763,48125903028,27466419795,18671,135693416856,117977608953,84452086724,33472519169],
    ![28060707783,12818645403,135980976783,38980706419,37055261416,15377,69307256141,3077135720,13914802920],
    ![21112375693,896490944,129262555742,24757,37566246342,24102179171,29749,60313836941,7519658923],
    ![19121130743,8002701129,52829431990,46918747959,42736807347,350898988271,17786329662,42257,12554769997],
    ![16420289897,12852664694,147771402925,1131093420,39534323047,399124713713,15194486335,11884390696,30421]]

def p (i : Fin 9) := (old i).2.1
def q (j : Fin 9) := (old j).2.2
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
lemma pairtest (i j : Fin 9) : A0 i j < q j ∧
    Nat.mod (A0 i j * p i) (q j) = Nat.mod N (q j) ∧
    (N < A0 i j * p i ∨
      (A0 i j = (old i).1.1 ∧ q j = (old i).2.2) ∨
      (A0 i j = (alt i).1.1 ∧ q j = (alt i).2.2)) := by
  revert i j
  decide

lemma roweq (i : Fin 9) : (alt i).2.1 = p i := by revert i; decide

lemma edge_eq {a b r s : ℕ} {e : E} (he : ok e)
    (hu : a*r + b*s = N) (hs : Nat.Prime s)
    (ha : a = e.1.1) (hr : r = e.2.1) (hst : s = e.2.2) :
    ((a,b),(r,s)) = e := by
  unfold ok at he
  rw [pool,mem_filter] at he
  have h := he.1
  have eq : e.1.1 * e.2.1 + e.1.2 * e.2.2 = N := h.2.1
  rw [← ha,← hr,← hst] at eq
  have hb : b = e.1.2 := Nat.eq_of_mul_eq_mul_right hs.pos (Nat.add_left_cancel (hu.trans eq.symm))
  rw [ha,hb,hr,hst]

lemma lookup (e : E) (he : ok e) (i j : Fin 9) (hr : e.2.1 = p i) (hs : e.2.2 = q j) :
    e = old i ∨ e = alt i := by
  rcases e with ⟨⟨a,b⟩,r,s⟩
  change r = p i at hr
  change s = q j at hs
  subst r s
  unfold ok at he
  rw [pool,mem_filter] at he
  have h := he.1
  have hm : a * p i + b * q j = N := h.2.1
  have ne : p i ≠ q j := h.2.2.1
  have hp : Nat.Prime (p i) := h.2.2.2.1
  have hq : Nat.Prime (q j) := h.2.2.2.2.1
  have hp2 : N < p i ^ 2 := h.2.2.2.2.2.1
  have hq2 : N < q j ^ 2 := h.2.2.2.2.2.2.1
  have ha : a * p i ≤ N := by omega
  have hlt : a < q j := by
    have hlt' : N < q j * p i := by
      rcases le_total (p i) (q j) with lt|lt
      · rw [pow_two] at hp2
        exact hp2.trans_le (Nat.mul_le_mul_right _ lt)
      · rw [pow_two] at hq2
        exact hq2.trans_le (Nat.mul_le_mul_left _ lt)
    exact lt_of_mul_lt_mul_right (ha.trans_lt hlt') (Nat.zero_le _)
  obtain ⟨hsmall,hrem,ways⟩ := pairtest i j
  have hx : Nat.ModEq (q j) (a * p i) N := by
    change Nat.mod (a * p i) (q j) = Nat.mod N (q j)
    rw [← hm]
    exact (Nat.add_mul_mod_self_right (a * p i) b (q j)).symm
  have hy : Nat.ModEq (q j) (A0 i j * p i) N := hrem
  have cop := (Nat.coprime_primes hq hp).mpr (Ne.symm ne)
  have eq := (Nat.ModEq.cancel_right_of_coprime cop (hx.trans hy.symm)).eq_of_lt_of_lt hlt hsmall
  rw [← eq] at ways
  rcases ways with ff|⟨ht,ht'⟩|⟨ht,ht'⟩
  · exact (ha.not_gt ff).elim
  · exact .inl (edge_eq (tab (di i)).1 hm hq ht rfl ht')
  · exact .inr (edge_eq (neg_alt i).1 hm hq ht (roweq i).symm ht')

end
end Twelve

namespace Twelve
open Finset
def deg (f : E → Side) (G : Finset E) (u : Side) :=
  (G.filter fun e => f e = u).card
def margins (G : Finset E) :=
  (∀ x, deg sr D x = deg sr G x) ∧ (∀ y, deg sc D y = deg sc G y)

lemma one_edge (f : E → Side) (g : Fin 9 → E)
    (injf : Function.Injective (fun i => f (g i))) (k : Fin 9) :
    deg f (univ.image g) (f (g k)) = 1 := by
  rw [deg,card_eq_one]
  refine ⟨g k,?_⟩
  ext e
  rw [mem_filter,mem_image,mem_singleton]
  constructor
  · rintro ⟨⟨i,_,rfl⟩,h⟩
    exact congrArg g (injf h)
  · rintro rfl
    exact ⟨⟨k,mem_univ _,rfl⟩,rfl⟩

lemma row_old : Function.Injective (fun i => sr (old i)) := by
  have h : ∀ i j, (old i).2.1 = (old j).2.1 → i = j := by decide
  exact fun _ _ e => h _ _ (congrArg (fun z : Side => z.1) e)
lemma col_old : Function.Injective (fun i => sc (old i)) := by
  have h : ∀ i j, (old i).2.2 = (old j).2.2 → i = j := by decide
  exact fun _ _ e => h _ _ (congrArg (fun z : Side => z.1) e)
lemma row_alt : Function.Injective (fun i => sr (alt i)) := by
  have h : ∀ i j, (alt i).2.1 = (alt j).2.1 → i = j := by decide
  exact fun _ _ e => h _ _ (congrArg (fun z : Side => z.1) e)
lemma col_alt : Function.Injective (fun i => sc (alt i)) := by
  have h : ∀ i j, (alt i).2.2 = (alt j).2.2 → i = j := by decide
  exact fun _ _ e => h _ _ (congrArg (fun z : Side => z.1) e)

lemma deg_pos (f : E → Side) (G : Finset E) (u : Side) :
    0 < deg f G u ↔ ∃ e ∈ G, f e = u := by
  simp [deg,card_pos,Finset.Nonempty]
lemma source (f : E → Side) (G : Finset E) (hd : ∀ x, deg f D x = deg f G x)
    {e : E} (he : e ∈ G) : ∃ i, f e = f (old i) := by
  have h := (deg_pos f G (f e)).mpr ⟨e,he,rfl⟩
  rw [← hd] at h
  obtain ⟨e',he',hh⟩ := (deg_pos _ _ _).mp h
  obtain ⟨i,_,rfl⟩ := mem_image.mp he'
  exact ⟨i,hh.symm⟩

lemma balance (f : E → Side) (h : Function.Injective (fun i => f (old i)))
    (h' : Function.Injective (fun i => f (alt i)))
    (same : ∀ i, ∃ j, f (old i) = f (alt j))
    (rev : ∀ i, ∃ j, f (alt i) = f (old j)) (u : Side) : deg f D u = deg f B u := by
  by_cases ex : ∃ i, u = f (old i)
  · obtain ⟨i,rfl⟩ := ex
    obtain ⟨j,hj⟩ := same i
    rw [D,one_edge f old h i,hj,B,one_edge f alt h' j]
  · have l : ¬0 < deg f D u := by
      rw [deg_pos]
      rintro ⟨e,he,hf⟩
      obtain ⟨i,_,rfl⟩ := mem_image.mp he
      exact ex ⟨i,hf.symm⟩
    have r : ¬0 < deg f B u := by
      rw [deg_pos]
      rintro ⟨e,he,hf⟩
      obtain ⟨i,_,rfl⟩ := mem_image.mp he
      obtain ⟨j,hj⟩ := rev i
      exact ex ⟨j,hf.symm.trans hj⟩
    omega

lemma same_row (i : Fin 9) : sr (old i) = sr (alt i) := by
  simp only [rsr]
  revert i
  decide
def roll : Fin 9 → Fin 9 := ![3,1,2,6,4,5,0,7,8]
lemma same_col (i : Fin 9) : sc (old i) = sc (alt (roll i)) := by
  simp only [csc]
  revert i
  decide
lemma balance_B : margins B := by
  refine ⟨balance sr row_old row_alt (fun i => ⟨i,same_row i⟩) (fun i => ⟨i,(same_row i).symm⟩),
    balance sc col_old col_alt (fun i => ⟨_,same_col i⟩) ?_⟩
  intro i
  have rr : ∀ i, ∃ j, roll j = i := by decide
  obtain ⟨j,rfl⟩ := rr i
  exact ⟨j,(same_col j).symm⟩

lemma uniq (G : Finset E) (f : E → Side) (hd : ∀ x, deg f D x = deg f G x)
    (hi : Function.Injective (fun i => f (old i)))
    (k : Fin 9) {a b : E} (ha : a ∈ G) (hb : b ∈ G)
    (fa : f a = f (old k)) (fb : f b = f (old k)) : a = b := by
  have h := (hd (f (old k))).symm.trans (one_edge f old hi k)
  rw [deg,card_eq_one] at h
  obtain ⟨v,hv⟩ := h
  have single (e : E) (he : e ∈ G) (hf : f e = f (old k)) : e = v := by
    rw [← mem_singleton, ← hv]
    exact mem_filter.mpr ⟨he,hf⟩
  exact (single a ha fa).trans (single b hb fb).symm
end Twelve

namespace Twelve
noncomputable section
open Finset
def active (i : Fin 39) := decide (i.val ≠ 2 ∧ i.val ≠ 14 ∧ i.val ≠ 26)
def phase : Fin 39 → Fin 36 := ![0,1,0,27,28,29,30,31,32,33,34,35,24,25,0,15,16,17,18,19,20,21,22,23,12,13,0,3,4,5,6,7,8,9,10,11,2,26,14]
def xp (k : Fin 12) := decide (Nat.mod k.val 4 = 0 ∨ Nat.mod k.val 4 = 3)
def yp (k : Fin 12) := decide (Nat.mod k.val 4 < 2)
lemma use_index (e : E) (h : e ∈ body ∪ B) : ∃ i, e = F i ∧ active i = true := by
  rcases mem_union.mp h with h|h
  · obtain ⟨ha,hb⟩ := mem_sdiff.mp h
    obtain ⟨i,hi,rfl⟩ := (all_mem e).mp ha
    refine ⟨i,rfl,?_⟩
    have test : ∀ i, active i ≠ true → sx i = false ∧ sy i = false := by decide
    by_contra hh
    exact hb (mem_filter.mpr ⟨ha,(negE_iff i).mpr (test i hh)⟩)
  · obtain ⟨k,_,rfl⟩ := mem_image.mp h
    have test : ∀ k, active (bi k) = true := by decide
    exact ⟨bi k,rfl,test k⟩

lemma label_unique {n : ℕ} {b b' : Bool} (h : label n b) (h' : label n b') : b = b' := by
  cases b <;> cases b' <;> try rfl
  · have hn : neg n := h
    have hp : pos n := h'
    linarith [hn.1,hp.1]
  · have hn : neg n := h'
    have hp : pos n := h
    linarith [hn.1,hp.1]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
lemma nextphase (i j : Fin 39) (a : active i = true) (b : active j = true)
    (h : if sx i = sy i then (F i).2.2 = (F j).2.2 ∧ sx i ≠ sx j
      else (F i).2.1 = (F j).2.1 ∧ sy i ≠ sy j) : phase j = phase i + 1 := by
  revert i j
  decide

lemma long_only (r : Cycle) (hr : walk r) (hs : sides r ⊆ body ∪ B) : False := by
  have ex := fun k => use_index (r k) (hs (mem_image_of_mem _ (mem_univ k)))
  choose f hf hf' using ex
  have shape (k : Fin 12) : sx (f k) = xp k ∧ sy (f k) = yp k := by
    obtain ⟨_,h,k',_⟩ := hr k
    rw [hf] at h k'
    refine ⟨label_unique (tab _).2.1 ?_, label_unique (tab _).2.2 ?_⟩
    · simpa only [label,xp,decide_eq_true_eq] using h
    · simpa only [label,yp,decide_eq_true_eq] using k'
  have step (k : Fin 12) : phase (f (k+1)) = phase (f k) + 1 := by
    apply nextphase _ _ (hf' _) (hf' _)
    simp only [(shape k).1,(shape k).2,(shape (k+1)).1,(shape (k+1)).2]
    have he := (hr k).2.2.2
    rw [hf k,hf (k+1)] at he
    have chk : ∀ k, if Nat.mod (k : Fin 12).val 2 = 0 then xp k = yp k ∧ xp k ≠ xp (k+1)
          else xp k ≠ yp k ∧ yp k ≠ yp (k+1) := by decide
    by_cases h : Nat.mod k.val 2 = 0
    · have h' := chk k
      rw [if_pos h] at h'
      obtain ⟨a,b⟩ := h'
      rw [if_pos a]
      rw [if_pos h] at he
      exact ⟨congrArg (fun z : Side => z.1) he,b⟩
    · have h' := chk k
      rw [if_neg h] at h' he
      rw [if_neg h'.1]
      exact ⟨congrArg (fun z : Side => z.1) he,h'.2⟩
  have sum := Fintype.sum_equiv (Equiv.addRight (1 : Fin 12))
    (fun k => phase (f k) + 1) (fun k => phase (f k)) (fun k => (step k).symm)
  rw [sum_add_distrib] at sum
  have z : (∑ _ : Fin 12, (1 : Fin 36)) = 0 := add_left_cancel (sum.trans (add_zero _).symm)
  exact (by decide : (∑ _ : Fin 12, (1 : Fin 36)) ≠ 0) z
end
end Twelve

namespace Twelve
open Finset

lemma strict (i : Fin 9) (h : i = 0 ∨ i = 3 ∨ i = 6) : old i ≠ alt (roll i) := by
  revert i
  decide

lemma alternatives (G : Finset E) (hok : ∀ e ∈ G, ok e) (hm : margins G) :
    G = D ∨ G = B := by
  have either (i : Fin 9) : old i ∈ G ∨ alt i ∈ G := by
    have hi : 0 < deg sr G (sr (old i)) := by
      rw [← hm.1, D, one_edge sr old row_old i]
      decide
    obtain ⟨e,he,hr⟩ := (deg_pos _ _ _).mp hi
    obtain ⟨j,hj⟩ := source sc G hm.2 he
    have h := lookup e (hok e he) i j (congrArg (fun z : Side => z.1) hr)
      (congrArg (fun z : Side => z.1) hj)
    rcases h with rfl|rfl
    · exact .inl he
    · exact .inr he
  have incompat (i : Fin 9) (h : i = 0 ∨ i = 3 ∨ i = 6) (a : old i ∈ G)
      (b : alt (roll i) ∈ G) : False :=
    strict i h (uniq G sc hm.2 col_old i a b rfl (same_col i).symm)
  have fixed (i : Fin 9) (hi : i ≠ 0 ∧ i ≠ 3 ∧ i ≠ 6) : old i ∈ G ∧ alt i ∈ G := by
    have h : ∀ i : Fin 9, i ≠ 0 ∧ i ≠ 3 ∧ i ≠ 6 → old i = alt i := by decide
    have ho := either i
    rw [h i hi] at ho ⊢
    exact ⟨ho.elim id id,ho.elim id id⟩
  have fill (g : Fin 9 → E) (key : ∀ i, sr (g i) = sr (old i)) (yes : ∀ i, g i ∈ G) :
      G = univ.image g := by
    ext e
    constructor
    · intro h
      obtain ⟨i,hi⟩ := source sr G hm.1 h
      exact mem_image.mpr ⟨i,mem_univ _,uniq G sr hm.1 row_old i (yes i) h (key i) hi⟩
    · intro h
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact yes i
  rcases either 0 with h|h
  · have three : old 3 ∈ G := (either 3).resolve_right (incompat 0 (by decide) h)
    have six : old 6 ∈ G := (either 6).resolve_right (incompat 3 (by decide) three)
    left
    apply fill old (fun _ => rfl)
    intro i
    fin_cases i <;> first | exact h | exact three | exact six | exact (fixed _ (by decide)).1
  · have six : alt 6 ∈ G := (either 6).resolve_left (fun e => incompat 6 (by decide) e h)
    have three : alt 3 ∈ G := (either 3).resolve_left (fun e => incompat 3 (by decide) e six)
    right
    apply fill alt (fun i => (same_row i).symm)
    intro i
    fin_cases i <;> first | exact h | exact three | exact six | exact (fixed _ (by decide)).2
end Twelve

namespace Twelve
noncomputable section
open Finset

def restrict2 (S : Finset E) (P Q : E → Prop) :=
  @Finset.filter E Q (fun _ => Classical.propDecidable _)
    (@Finset.filter E P (fun _ => Classical.propDecidable _) S)

lemma rest_iff (S : Finset E) (P Q : E → Prop) (e : E) :
    e ∈ restrict2 S P Q ↔ (e ∈ S ∧ P e) ∧ Q e := by
  classical
  unfold restrict2
  rw [mem_filter,mem_filter]

lemma both_ok (S : Finset E) (P Q : E → Prop) (R : E → Prop) (imp : ∀ e, P e ↔ e ∈ S ∧ R e)
    (hp : ∀ i, P (alt i) ∧ Q (alt i)) (hs : ∀ e, P e → ok e) :
    B ⊆ restrict2 S P Q ∧ ∀ G, G ⊆ restrict2 S P Q → margins G → G = D ∨ G = B := by
  constructor
  · intro e he
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    exact (rest_iff S P Q _).mpr ⟨⟨((imp _).mp (hp i).1).1,(hp i).1⟩,(hp i).2⟩
  · intro G hg hm
    exact alternatives G (fun e he => hs _ ((rest_iff S P Q _).mp (hg he)).1.2) hm

end
end Twelve
open Twelve in
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 4000 in
theorem Conjectures.TriangleLogSaving.Es02 : (open scoped Classical in
∃ n : ℕ, 4 ≤ n ∧ Even n ∧ 11^16 ≤ n ∧ n < 12^16 ∧
let L := 1 + Real.log n
let m := ⌊(n:ℝ)/L^12⌋₊
let J := Finset.Icc 1 n
let E := ((J ×ˢ J) ×ˢ (J ×ˢ J)).filter fun e =>
  let a := e.1.1
  let b := e.1.2
  let p := e.2.1
  let q := e.2.2
  a*p+b*q = n ∧ p ≠ q ∧ p.Prime ∧ q.Prime ∧ n < p^2 ∧ n < q^2 ∧
  m < a*p ∧ a*p+m < n ∧ n < a^4 ∧ b^3 ≤ n ∧
  (a:ℝ)*Real.exp (L^(3/50:ℝ)) < b
let c := fun a : ℕ => -(∑ d ∈ (Finset.Icc 1 a).filter (fun d => d ∣ a ∧ d^16 ≤ n),
  (ArithmeticFunction.moebius d : ℝ))
let sig := fun u : ℕ => (Finset.Icc 1 n).filter fun d => d^16 ≤ n ∧ d ∣ u
let sr := fun e : ((ℕ × ℕ) × (ℕ × ℕ)) => (e.2.1, sig e.1.1)
let sc := fun e : ((ℕ × ℕ) × (ℕ × ℕ)) => (e.2.2, sig e.1.2)
let pos := fun x : ℕ => c x = 1 ∧ ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ sig x = {1,u,v}
let neg := fun x : ℕ => c x = -1 ∧ sig x = {1}
let allowed := fun e : ((ℕ × ℕ) × (ℕ × ℕ)) => e ∈ E ∧ Odd e.1.1 ∧ Odd e.1.2 ∧
 (pos e.1.1 ∨ neg e.1.1) ∧ (pos e.1.2 ∨ neg e.1.2)
let pick := fun (H : Finset ((ℕ × ℕ) × (ℕ × ℕ))) (f : ((ℕ × ℕ) × (ℕ × ℕ)) → Prop) =>
 @Finset.filter _ f (fun _ => Classical.propDecidable _) H
let H := pick E allowed
let nn := pick H fun e => neg e.1.1 ∧ neg e.1.2
let walk12 := fun r : (Fin 12 → ((ℕ × ℕ) × (ℕ × ℕ))) =>
 ∀ i : Fin 12, allowed (r i) ∧
  (if i.val % 4 = 0 ∨ i.val % 4 = 3 then pos (r i).1.1 else neg (r i).1.1) ∧
  (if i.val % 4 < 2 then pos (r i).1.2 else neg (r i).1.2) ∧
  (if i.val % 2 = 0 then sc (r i) = sc (r (i+1)) else sr (r i) = sr (r (i+1)))
let ring12 := fun r : (Fin 12 → ((ℕ × ℕ) × (ℕ × ℕ))) => walk12 r ∧
 Function.Injective (fun j : Fin 6 => sr (r ⟨2*j.val, by omega⟩)) ∧
 Function.Injective (fun j : Fin 6 => sc (r ⟨2*j.val, by omega⟩))
let edges12 := fun r : (Fin 12 → ((ℕ × ℕ) × (ℕ × ℕ))) => Finset.univ.image r
let pack12 := fun R : Finset (Fin 12 → ((ℕ × ℕ) × (ℕ × ℕ))) =>
 (∀ r ∈ R, ring12 r) ∧ ∀ r ∈ R, ∀ t ∈ R, r ≠ t → Disjoint (edges12 r) (edges12 t)
let links := fun H : (Finset ((ℕ × ℕ) × (ℕ × ℕ))) => H.filter fun e => c e.1.1 = -1 ∧ c e.1.2 = -1
let body := fun H : (Finset ((ℕ × ℕ) × (ℕ × ℕ))) => H \ links H
let dr := fun (A : (Finset ((ℕ × ℕ) × (ℕ × ℕ)))) (x : (ℕ × Finset ℕ)) => (A.filter fun e => sr e = x).card
let dc := fun (A : (Finset ((ℕ × ℕ) × (ℕ × ℕ)))) (y : (ℕ × Finset ℕ)) => (A.filter fun e => sc e = y).card
let margins := fun D B : (Finset ((ℕ × ℕ) × (ℕ × ℕ))) => (∀ x, dr D x = dr B x) ∧ (∀ y, dc D y = dc B y)
let works := fun (P : (Finset (Fin 12 → ((ℕ × ℕ) × (ℕ × ℕ))))) (B : (Finset ((ℕ × ℕ) × (ℕ × ℕ)))) =>
 let A := P.biUnion edges12
 margins (links A) B ∧ ∀ t, ring12 t → ¬ (edges12 t ⊆ body A ∪ B)
∃ P, pack12 P ∧ P.card = 3 ∧
 let D := links (P.biUnion edges12)
 ∃ B, B ⊆ nn ∧ B ≠ D ∧ works P B ∧ (D \ B).card = 3 ∧
  ∀ U, U ⊆ nn → margins D U → U = D ∨ U = B) := by
  classical
  refine ⟨N,by decide,⟨25000000000000001,rfl⟩,by decide,by decide,?_⟩
  extract_lets L' m J' E' c' sig' sr' sc' pos' neg' allowed pick H nn walk12 ring12 edges12 pack12 links' body' dr dc margins' works
  have both' := both_ok pool ok (fun e => neg e.1.1 ∧ neg e.1.2) (fun e =>
    Odd e.1.1 ∧ Odd e.1.2 ∧ (pos e.1.1 ∨ neg e.1.1) ∧ (pos e.1.2 ∨ neg e.1.2))
    (fun _ => Iff.rfl) neg_alt (fun _ h => h)
  have valid : pack12 pack := by
    constructor
    · intro r hr
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hr
      exact ⟨cycle i,(rinj i).1,(rinj i).2⟩
    · intro r hr t ht ne
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hr
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ht
      exact apart i j (fun h => ne (congrArg Twelve.ring h))
  have ed : links' (pack.biUnion edges12) = D := link_id
  refine ⟨pack,valid,packcard,B,both'.1,?_,?_,?_,?_⟩
  · rw [ed]
    exact diff
  · unfold works
    refine ⟨?_,fun t ht hs => long_only t ht.1 hs⟩
    change margins' (links' (pack.biUnion edges12)) B
    rw [ed]
    exact balance_B
  · rw [ed]
    exact changed
  · intro G hg hm
    rw [ed] at hm ⊢
    exact both'.2 G hg hm
